# Formalization of `arXiv:2603.23709v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All counterexamples, literal disproofs, and sharp amended theorems below are formalized strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2603_23709` against `LFD-in-two-variables.tex` (`arXiv:2603.23709v1`).

### 1. `Theorem \ref{th3.4}` (`LFD-in-two-variables.tex:363–370`)

- **Compiled statement**: For $D = aX\frac{\partial}{\partial X} + (amY + X^m)\frac{\partial}{\partial Y}$ ($a \in \mathbb{K}^*$, $m \geq 2$), the theorem states
  $$\operatorname{Aut}_D(\mathbb{K}[X,Y]) = \{(\alpha^m X,\, \alpha Y + \beta X^m) \mid \alpha \in \mathbb{K}^*,\ \beta \in \mathbb{K}\},$$
  inverting the exponent $m$ relative to the proof text (`L372`, which derives $\rho(X) = cX$ and $\alpha = c^m$).
- **Counterexample & literal disproof (`DerivationIsotropy.lean`)**: Over $\mathbb{C}$ at $a = 1$, $m = 2$, the diagonal automorphism $\rho(X_0, X_1) = (4 X_0, 2 X_1)$ ($\alpha = 2$, $\beta = 0$) fails to commute with $D = X_0 \partial_0 + (2 X_1 + X_0^2)\partial_1$. Proved in `Papers.arxiv_2603_23709.th34_counterexample` and `Papers.arxiv_2603_23709.th34_literal_disproof`.
- **Formalization**: `Papers.arxiv_2603_23709.mem_isotropySubgroup_powerShearDeriv_iff` establishes $\operatorname{Aut}_K(K[X_0, X_1])_D = \{(c X_0,\, c^m X_1 + \beta X_0^m) \mid c \in K^\times, \beta \in K\}$ for every `a ≠ 0` and `1 ≤ m` over any field `K` of characteristic zero.

### 2. `Theorem \ref{th3.7}` / `\label{tlinear}` (`LFD-in-two-variables.tex:456–462`)

- **Compiled statement**: For $D = aX\frac{\partial}{\partial X} + bY\frac{\partial}{\partial Y}$ with $a, b \in \mathbb{K}^*$ and $a \neq b$, the theorem omits positive-integer resonance exclusions and states $\operatorname{Aut}_D(\mathbb{K}[X,Y]) = \{(\alpha X, \beta Y) \mid \alpha, \beta \in \mathbb{K}^*\}$.
- **Counterexample & literal disproof (`LinearDerivationIsotropy.lean`)**: Over $\mathbb{C}$ at $a = 1$, $b = 2$, the nonlinear shear $\rho(X_0, X_1) = (X_0, X_1 + X_0^2)$ commutes with $D = X_0 \partial_0 + 2 X_1 \partial_1$. Proved in `Papers.arxiv_2603_23709.th37_counterexample` and `Papers.arxiv_2603_23709.th37_literal_disproof`.
- **Formalization**: `Papers.arxiv_2603_23709.mem_isotropySubgroup_diagDeriv_nonresonant_iff` proves the diagonal isotropy characterization under the exact non-resonance hypothesis `∀ m : ℕ, 2 ≤ m → b ≠ (m : K) * a ∧ a ≠ (m : K) * b`, while `Papers.arxiv_2603_23709.mem_isotropySubgroup_diagDeriv_resonant_right_iff` (`b = m a`) and `Papers.arxiv_2603_23709.mem_isotropySubgroup_diagDeriv_resonant_left_iff` (`a = m b`, `m ≥ 2`) characterize the resonant isotropy groups in full.

### 3. Section 4.2 LFA Classification Theorem & Exponential-Image Claim (`LFD-in-two-variables.tex:755–778, 845`)

- **Compiled statement**: The Section 4.2 classification asserts that every $\psi \in \operatorname{LFA}(\mathbb{C}[X,Y])$ conjugates to one of the four families `(1)`–`(4)` (with `powerShearAut` `(e^a X, e^{am} Y + e^{am} X^m)` as `(3)` and linear maps as `(4)`), and the proofs (`L773–778`, `L845`) assert that every locally finite plane automorphism is of the form $\exp(D)$ for some $D \in \operatorname{LFD}(\mathbb{C}[X,Y])$. This omits the root-of-unity resonant shear normal forms $(\zeta X_0, \zeta^m X_1 + X_0^m g(X_0^d))$ where $\zeta$ is a primitive $d$-th root of unity ($d \geq 1$).
- **Counterexample & literal disproofs (`LfaClassificationErrata.lean`)**: The plane automorphism `Papers.arxiv_2603_23709.resonantShearCounterexample` given by $(X_0, X_1) \mapsto (-X_0, X_1 + X_0^2 + X_0^4)$ is locally finite (`resonantShearCounterexample_isLocallyFinite`), is not conjugate in $\operatorname{Aut}(\mathbb{C}[X_0, X_1])$ to any of the four listed forms (`Papers.arxiv_2603_23709.resonantShearCounterexample_not_conj_literal`, `Papers.arxiv_2603_23709.lfaClassification_literal_disproof`), and is not $\exp(D)$ for any locally finite derivation $D$ (`Papers.arxiv_2603_23709.resonantShearCounterexample_not_mem_range_exp`).
- **Formalization**: `Papers.arxiv_2603_23709.algEquiv_isLocallyFinite_plane_classification_paper` in `LfaNormalForms.lean` restores the complete seven-branch classification including root-of-unity resonant shears.

### 4. `Theorem \ref{th:IsotropyLFA}` (`LFD-in-two-variables.tex:788–856`) and `Remark \ref{rem:linear-resonance}` (`L784–786`)

- **Compiled statements & discrepancies**:
  - **Branch `(1)` (`L794–799`)**: `f = 0` is not excluded; when `f = 0`, `shearAut 0 = 1` commutes with `(X_1, X_0)`, giving a counterexample to the stated triangular description (`thIsotropyLFA_branch1_counterexample`, `thIsotropyLFA_branch1_literal_disproof`).
  - **Branch `(2)` (`L801–810`)**: Both the `e^b = 1` case (e.g. `b = 0`) and the `e^b ≠ 1` case at roots of unity (e.g. `b = πi`, `e^b = -1`) admit nonlinear upper shears `(X_0 + X_1^2, X_1)` in the isotropy subgroup, giving a counterexample to the stated constant-shift descriptions (`thIsotropyLFA_branch2_eq_one_counterexample`, `thIsotropyLFA_branch2_ne_one_counterexample`, `thIsotropyLFA_branch2_literal_disproof`).
  - **Branch `(3)` (`L812–817`)**: Requires `a ∉ 2πi ℚ` rather than `a ∈ ℂ^*`. At `a = 2πi` and `a = πi` (`m = 2`), `(X_0, X_1 + 1)` and `(X_0, X_1 + X_0^4)` commute with `powerShearAut a 2` (`thIsotropyLFA_branch3_counterexample_two_pi_i`, `thIsotropyLFA_branch3_counterexample_pi_i`, `thIsotropyLFA_branch3_literal_disproof`).
  - **Branch `(4b)` (`L829–833`) & `Remark \ref{rem:linear-resonance}` (`L784–786`)**: The literal condition `μ₁^k μ₂^l = μ_i → (k,l) = e_i` never holds when `μ₁ = μ₂` (`Papers.arxiv_2603_23709.scalar_not_isNonResonantLinearAut`), and without excluding roots of unity `(e^λ)^d = 1`, nonlinear shears such as `(X_0, X_1 + X_0^3)` at `λ = πi` commute with `e^λ Id` (`thIsotropyLFA_branch4b_unrestricted_disproof`).
  - **Branch `(4c)` (`L835–840`)**: Even under non-root-of-unity eigenvalues (`λ = 1`), the literal formula `{ (α X_0 + γ X_1, β X_1) | α β ≠ 0 }` omits `α = β`: `(2 X_0, X_1)` fails to commute with `(e(X_0 + X_1), e X_1)` (`thIsotropyLFA_branch4c_counterexample`, `thIsotropyLFA_branch4c_literal_disproof`). At roots of unity (`λ = πi`), nonlinear automorphisms `(X_0 + X_1^3, X_1)` also lie in the isotropy subgroup (`thIsotropyLFA_branch4c_rootOfUnity_counterexample`).
- **Formalization**: `AutomorphismIsotropy.lean` establishes exact characterizations for every normal form (`isotropySubgroup_shearAut_zero`, `mem_isotropySubgroup_shearAut_iff`, `mem_isotropySubgroup_shiftScaleAut_{iff,nonRoot_iff,primitiveRoot_iff,one_iff}`, `mem_isotropySubgroup_powerShearAut_{iff,nonRoot_iff}`, `mem_isotropySubgroup_rootOfUnityShearAut_of_ne_zero_iff`, `mem_isotropySubgroup_diagAut_{iff,nonresonant_iff}`, `mem_isotropySubgroup_scalarAut_{nonRoot_iff,primitiveRoot_iff}`, `mem_isotropySubgroup_jordanAut_{iff,nonRoot_iff,primitiveRoot_iff,one_iff}`, and `exists_isNonResonantLinearAut_exp_witness`), and `LfaIsotropyClassification.lean` assembles the global theorem `Papers.arxiv_2603_23709.lfa_isotropySubgroup_classification_repaired` and joint non-vacuity witness `Papers.arxiv_2603_23709.thIsotropyLFA_nonvacuity_witnesses`.

## Source & Attribution

- **Title**: *On isotropy group of locally finite derivations on $\mathbb{K}[X,Y]$*
- **Author(s)**: Luis Cid, Marcelo Veloso
- **Copyright**: Copyright © 2026 Luis Cid, Marcelo Veloso (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.23709 (`arXiv:2603.23709v1`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every compiled definition, construction, lemma, proposition, theorem, remark, and example in `LFD-in-two-variables.tex` (`arXiv:2603.23709v1`, lines 1–863 up to `\end{document}`), built inside `namespace Papers.arxiv_2603_23709` on shared `Mathlib` and `PaperLib` carriers (`PaperLib.RingTheory.LocallyFiniteDerivation.*` and `PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneAutomorphism`).

All theorems and disproofs are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorems. Four compiled statements in `arXiv:2603.23709v1` contain mathematical discrepancies in their literal wording; for each one, this formalization proves explicit counterexamples and literal disproofs under standard Lean axioms together with sharp amended theorems covering all normal forms and downstream results (detailed in `## Formalization Notes`):

- `Theorem \ref{th3.4}` (`LFD-in-two-variables.tex:363–370`): repaired in `Papers.arxiv_2603_23709.mem_isotropySubgroup_powerShearDeriv_iff` (disproof in `th34_literal_disproof`).
- `Theorem \ref{th3.7}` (`LFD-in-two-variables.tex:456–462`): repaired in `mem_isotropySubgroup_diagDeriv_nonresonant_iff`, `mem_isotropySubgroup_diagDeriv_resonant_right_iff`, and `mem_isotropySubgroup_diagDeriv_resonant_left_iff` (disproof in `th37_literal_disproof`).
- Section 4.2 LFA classification theorem and exponential-surjectivity proof (`LFD-in-two-variables.tex:755–778, 845`): repaired in `algEquiv_isLocallyFinite_plane_classification_paper` (disproofs in `lfaClassification_literal_disproof` and `resonantShearCounterexample_not_mem_range_exp`).
- `Theorem \ref{th:IsotropyLFA}` and `Remark \ref{rem:linear-resonance}` (`LFD-in-two-variables.tex:784–856`): repaired across all branches in `AutomorphismIsotropy.lean` and globally in `lfa_isotropySubgroup_classification_repaired` (branch disproofs in `AutomorphismIsotropyErrata.lean`).

## Module Map

- [`Papers/arxiv_2603_23709.lean`](Papers/arxiv_2603_23709/): root export module re-exporting all nine submodules.
- [`Preliminaries.lean`](Papers/arxiv_2603_23709/Preliminaries.lean): univariate and two-variable locally finite derivation classifications (`Lemma \ref{lfdclas}`), bivariate polynomial correspondences `bivarEquiv`, and `2 × 2` linear Jordan normal form reductions.
- [`DerivationIsotropy.lean`](Papers/arxiv_2603_23709/DerivationIsotropy.lean): nontriviality (`Proposition \ref{cor:nontrivial}`), the simple-derivation remark at `LFD-in-two-variables.tex:247–249` (`not_isSimpleDifferentialRing_of_isLocallyFinite`), `Theorem \ref{th3.2}`, `Theorem \ref{th3.3}` (including `b = 0`), and literal disproof + adjusted formulation of `Theorem \ref{th3.4}`.
- [`LinearDerivationIsotropy.lean`](Papers/arxiv_2603_23709/LinearDerivationIsotropy.lean): linear Jordan reduction (`Remark \ref{obslinear}`), `Theorem \ref{th3.6}`, literal disproof + non-resonant/resonant repairs of `Theorem \ref{th3.7}`, and `Theorem \ref{th3.8}`.
- [`ExponentialIsotropy.lean`](Papers/arxiv_2603_23709/ExponentialIsotropy.lean): conjugation diagram (`\eqref{eq:conj-exp}`), `Lemma \ref{lem:comm-exp}`, `Proposition \ref{prop:LND-equality}`, `Example \ref{ex:semisimple-diff}`, `Proposition \ref{prop:criterion-equality}`, `Corollary \ref{cor:ker-subgroup}`, `Remark \ref{rem:Jordan}`, and exponential realizations of the plane normal forms.
- [`LfaNormalForms.lean`](Papers/arxiv_2603_23709/LfaNormalForms.lean): normal-form automorphisms (`shearAut`, `shiftScaleAut`, `powerShearAut`, `jordanAut`), repaired Section 4.2 LFA classification (`Remark \ref{rem:BassMeisters}`), and linear resonance predicates and examples (`Remark \ref{rem:linear-resonance}`).
- [`LfaClassificationErrata.lean`](Papers/arxiv_2603_23709/LfaClassificationErrata.lean): explicit counterexample `(-X_0, X_1 + X_0^2 + X_0^4)` refuting the literal four-case Section 4.2 LFA classification and the claim that every locally finite plane automorphism is exponential.
- [`AutomorphismIsotropyErrata.lean`](Papers/arxiv_2603_23709/AutomorphismIsotropyErrata.lean): explicit counterexamples and literal disproofs for `Theorem \ref{th:IsotropyLFA}` branches `(1)`, `(2)` (`e^b = 1` and `e^b ≠ 1`), `(3)`, `(4b)`, and `(4c)`.
- [`AutomorphismIsotropy.lean`](Papers/arxiv_2603_23709/AutomorphismIsotropy.lean): sharp per-normal-form isotropy subgroup characterizations (including non-root, primitive root-of-unity, and unipotent/resonant regimes) and explicit non-resonance witness (`log 2`, `log 3`).
- [`LfaIsotropyClassification.lean`](Papers/arxiv_2603_23709/LfaIsotropyClassification.lean): global repaired isotropy classification `lfa_isotropySubgroup_classification_repaired` and joint non-vacuity witness `thIsotropyLFA_nonvacuity_witnesses`.
