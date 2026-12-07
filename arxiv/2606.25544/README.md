# Commutants of Complex Symmetric Weighted Composition Operators on Fock Space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Aakriti Sharma, *Commutants of complex symmetric weighted composition operators on Fock space* (`arXiv:2606.25544v1`).

## Formalization Notes

All references below refer to the compiled preprint `arXiv:2606.25544v1` (Sections 1–4).

### 1. Section 2, Definition 2(iii): Normality Condition

- **Source location**: `main.tex`, lines 172–177 (Section 2, Definition 2(iii)).
- **Note**: Definition 2(iii) states that a bounded linear operator $\mathcal{T}$ is normal if $\mathcal{T}\mathcal{T}^* = \mathcal{T}^*\mathcal{T}$ *or* $\|\mathcal{T}\| = \|\mathcal{T}^*\|$. Because $\|\mathcal{T}\| = \|\mathcal{T}^*\|$ holds for every bounded linear operator on a Hilbert space, the second disjunct does not characterize normality (likely reflecting an omitted vector argument, $\|\mathcal{T}x\| = \|\mathcal{T}^*x\|$ for all $x$).
- **Counterexample**: `Papers.arxiv_2606_25544.def2_norm_adjoint_not_normal` in [Basic.lean](Papers/arxiv_2606_25544/Basic.lean) exhibits the bounded weighted composition operator $W_{1, z/2 + 1}$ on `FockSpace`, which satisfies $\|T\| = \|T^*\|$ while $T T^* \neq T^* T$ at $K_0(0)$.
- **Amended formalization**: `IsNormalOp` adopts the standard operator identity $T T^* = T^* T$ used throughout Section 4 of the preprint.

### 2. Section 3, Lemma 1: Nonvanishing Hypothesis in the Forward Direction

- **Source location**: `main.tex`, lines 206–215 (Section 3, Lemma 1).
- **Note**: Lemma 1 states unconditionally that $W_{f,g} \in \{W_{\psi,\varphi}\}'$ if and only if $f \cdot (\psi \circ g) = \psi \cdot (f \circ \varphi)$ and $\varphi \circ g = g \circ \varphi$ (printing $f \circ \phi$ in line 207). The forward implication can fail when $f \cdot (\psi \circ g) \equiv 0$, since both compositions $W_{f,g} W_{\psi,\varphi}$ and $W_{\psi,\varphi} W_{f,g}$ vanish identically even when $\varphi \circ g \neq g \circ \varphi$.
- **Counterexample**: `Papers.arxiv_2606_25544.erratum_lemma1_commutant_without_composition` in [Errata.lean](Papers/arxiv_2606_25544/Errata.lean) takes $\psi(z) = z - 1$, $\varphi(z) = 0$, $f(z) = z$, and $g(z) = 1$, giving bounded operators on `FockSpace` with $f \not\equiv 0$, $\psi \not\equiv 0$, and $W_{f,g} \in \{W_{\psi,\varphi}\}'$, while $\varphi(g(0)) = 0 \neq 1 = g(\varphi(0))$.
- **Amended formalization**: `lemma1_commutant_symbols_of_suff` proves sufficiency unconditionally, and `lemma1_commutant_iff` establishes the equivalence under the explicit nonvanishing assumption `∃ z₀ : ℂ, f z₀ * ψ (g z₀) ≠ 0` (automatic in Theorem 3 where $f \not\equiv 0$ and $\psi(z) = C e^{Dz}$ with $C \neq 0$). (In Lemma 2, writing $d = B/(1-A)$ and deducing $g(d) = d$ from $\varphi(g(d)) = g(d)$ likewise presupposes $A \neq 1$, i.e., a unique fixed point of $\varphi$, while the stated assumption $d \neq 0$ is unnecessary; `lemma2_shared_fixed_point` and `lemma2_shared_fixed_point_unique` make the unique fixed point explicit and drop $d \neq 0$.)

### 3. Section 3, Theorem 3: Exponent Sign, Boundedness, and Root-of-Unity Slope

- **Source location**: `main.tex`, lines 288–366 (Section 3, Theorem 3, Eq. (3.1)).
- **Discrepancies**:
  1. **Sign inversion**: The statement (line 295) writes $\eta = \alpha(\beta - 1)$, whereas Lemma 3 (line 232) and the proof of Theorem 3 (line 340) obtain $\eta = \alpha(1 - \beta)$. Whenever $\alpha \neq 0$ and $\beta \neq 1$, the printed sign $\alpha(\beta - 1)$ violates $f \cdot (\psi \circ g) = \psi \cdot (f \circ \varphi)$.
  2. **Omitted boundedness condition**: The converse direction does not include the Fock-space boundedness criterion on $\beta$, namely $|\beta| < 1$ or ($|\beta| = 1$ and $\eta + \beta \overline{(1 - \beta) d} = 0$). Symbols with $|\beta| > 1$ do not define bounded operators on `FockSpace`.
  3. **Root-of-unity slope $A$**: When $|A| = 1$ and $A^n = 1$ for some $n > 0$ (with $A \neq 1$), the eigenspaces of $W_{\psi,\varphi}$ are infinite-dimensional rather than spanned by a single $\Omega_k$, allowing bounded commuting weighted composition operators whose weight $f$ is not of exponential-affine form. (Separately, the proof's one-dimensionality step at $A = 0$ does not hold directly because $\ker W_{\psi,\varphi} = \{h : h(B) = 0\}$ is infinite-dimensional (of codimension one); however, the theorem's conclusion at $A = 0$ still holds via the boundedness growth estimate and Liouville's theorem.)
- **Counterexamples**: In [Errata.lean](Papers/arxiv_2606_25544/Errata.lean):
  - `erratum_theorem3_sign_forward` and `erratum_theorem3_sign_backward` refute the printed sign $\eta = \alpha(\beta - 1)$ in both directions using $a = 1, b = 0, c = 1$, $\varphi(z) = z/2 + 1$, $\psi(z) = e^z$, and $\beta = 0$.
  - `erratum_theorem3_unbounded` shows that $\varphi(z) = 0$, $\psi(z) = 1$, $\beta = 2$, $g(z) = 2z$, $f(z) = 1$ satisfies Eq. `(3.1)` without inducing a bounded operator on `FockSpace`.
  - `erratum_theorem3_root_of_unity` takes $a = 1, b = 0, c = 1$, $\varphi(z) = -z + 2$ ($A = -1$), $\psi(z) = e^{2z}$, $g(z) = z/2 + 1/2$, and $f(z) = (1 + (z - 1)^2) e^{(z - 1)/2}$, producing a bounded operator in $\{W_{\psi,\varphi}\}'$ with $f(1) = 1 \neq 0$ that is not of the form $f(d) e^{\eta(z-d)}$.
- **Amended formalization**: `theorem3_commutant_iff` and `theorem3_commutant_iff_of_params` in [Commutant.lean](Papers/arxiv_2606_25544/Commutant.lean) use $\eta = \alpha_0(1 - \beta)$, include the boundedness condition on $\beta$, and assume `∀ n : ℕ, 0 < n → A ^ n ≠ 1` (covering both $|A| < 1$ including $A = 0$, and non-root-of-unity unit slopes $|A| = 1$).

### 4. Section 4, Theorem 4: Self-Adjointness and Normality Conditions

- **Source location**: `main.tex`, lines 416–447 (Section 4, Theorem 4).
- **Discrepancies**:
  1. **Self-adjointness (Part 1)**: States that $W_{f,g}$ is self-adjoint if and only if $d = \alpha$ and $f(d), \beta, d, \alpha \in \mathbb{R}$. First, the degenerate cases $f(d) = 0$ (zero operator) and $\beta = 1$ ($W_{f,g} = f(d) I$) are self-adjoint whenever $f(d) \in \mathbb{R}$ regardless of $d$ and $\alpha$. Second, even when $f(d) \neq 0$ and $\beta \neq 1$, the proof step inferring $\eta, d \in \mathbb{R}$ from $\eta d = \overline{\eta}\overline{d}$ (line 433) and $d = \alpha$ from $(1 - \beta) d = \overline{\eta}$ (line 435) is invalid: the exact condition is $f(d) \in \mathbb{R}$, $\beta \in \mathbb{R}$, and $\alpha = \overline{d}$, in which case $\eta d = (1 - \beta)|d|^2 \in \mathbb{R}$ holds even when $d$ and $\alpha$ are non-real.
  2. **Normality (Part 2)**: States that $W_{f,g}$ is normal if and only if $\alpha = \overline{d}$, omitting the degenerate normal branches $f(d) = 0$ and $\beta = 1$ as well as the standing boundedness assumption on $(f, g)$.
- **Counterexamples**:
  - `erratum_theorem4_selfAdjoint_nonreal` in [Errata.lean](Papers/arxiv_2606_25544/Errata.lean) (and `theorem4_part1_counterexample` in [SelfAdjointNormal.lean](Papers/arxiv_2606_25544/SelfAdjointNormal.lean)) constructs a nondegenerate self-adjoint commuting operator with $d \notin \mathbb{R}$, $\alpha_0 = \overline{d} \notin \mathbb{R}$, and $d \neq \alpha_0$.
  - `erratum_theorem4_normal_degenerate` and `erratum_theorem4_normal_unbounded` in [Errata.lean](Papers/arxiv_2606_25544/Errata.lean) (and `theorem4_part2_counterexample` in [SelfAdjointNormal.lean](Papers/arxiv_2606_25544/SelfAdjointNormal.lean)) exhibit the $\beta = 1$ normal branch with $\alpha_0 \neq \overline{d}$ and an unbounded symbol pair with $\alpha_0 = \overline{d}$ and $\beta = 2$.
- **Amended formalization**: `theorem4_selfAdjoint_iff` and `theorem4_normal_iff` in [SelfAdjointNormal.lean](Papers/arxiv_2606_25544/SelfAdjointNormal.lean) characterize self-adjointness by `fd = 0 ∨ (fd.im = 0 ∧ β.im = 0 ∧ (β = 1 ∨ α₀ = starRingEnd ℂ d))` and normality (given `IsWeightedCompSymbol f g`) by `fd = 0 ∨ β = 1 ∨ α₀ = starRingEnd ℂ d`.

### 5. Section 4, Example 1: Conjugation Parameters and Symbol Boundedness

- **Source location**: `main.tex`, lines 448–454 (Section 4, Example 1).
- **Discrepancies**: The example sets $(a, b, c) = (0, i, 1/2)$, which violates all three admissibility conditions for $J_{a,b,c}$ ($|a| = 1$, $\overline{a}b + \overline{b} = 0$, and $|c|^2 e^{|b|^2} = 1$), and sets $\beta = i$ with $f(z) = 2 e^{(-1-i)(z-2)}$ (using the inverted sign $\eta = \alpha(\beta - 1) = -1 - i$), which neither defines a bounded operator on `FockSpace` (since $|\beta| = 1$ and $\eta + \beta\overline{(1-\beta)d} = -3 + i \neq 0$) nor satisfies $f \cdot (\psi \circ g) = \psi \cdot (f \circ \varphi)$.
- **Counterexample**: `erratum_example1_invalid_params` and `erratum_example1_unbounded_not_commuting` in [Errata.lean](Papers/arxiv_2606_25544/Errata.lean) (and `example1_source_discrepancies` in [SelfAdjointNormal.lean](Papers/arxiv_2606_25544/SelfAdjointNormal.lean)).
- **Amended formalization**: `example1_repaired` in [SelfAdjointNormal.lean](Papers/arxiv_2606_25544/SelfAdjointNormal.lean) retains $\varphi(z) = z/2 + 1$ and $\psi(z) = \tfrac{1}{2} e^{iz/2}$ ($d = 2, \alpha_0 = i$), uses valid conjugation parameters $a = (-3 + 4i)/5$, $b = (6 - 3i)/5$, $c = e^{-9/10}$, and takes $\beta = i/2$ ($|\beta| < 1$), $\eta = \alpha_0(1 - \beta) = 1/2 + i$, $g(z) = (i/2) z + (2 - i)$, and $f(z) = 2 e^{(1/2 + i)(z - 2)}$, yielding a bounded operator in $\{W_{\psi,\varphi}\}'$ that is neither self-adjoint nor normal.

## Source & Attribution

- **Title**: *Commutants of complex symmetric weighted composition operators on Fock space*
- **Author(s)**: Aakriti Sharma
- **Copyright**: Copyright © 2026 Aakriti Sharma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.25544 (`arXiv:2606.25544v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in Sections 1–4 of the compiled preprint (`arXiv:2606.25544v1`) are formalized in Lean 4 inside `namespace Papers.arxiv_2606_25544` on the classical planar Bargmann–Fock Hilbert space `Complex.BargmannFockSpace 1`, using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Where statements in `arXiv:2606.25544v1` omit hypotheses, contain sign inversions, or use invalid example parameters (detailed with compiling `FockSpace` counterexamples in `## Formalization Notes`), the main Lean theorems formalize the repaired, mathematically exact statements while `Basic.lean`, `SelfAdjointNormal.lean`, and `Errata.lean` document the exact boundaries of the original statements.

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
|---|---|---|
| Section 1, Eq. (1.1) | [Basic.lean](Papers/arxiv_2606_25544/Basic.lean) | `FockSpace`, `fockKernel`, `IsWeightedCompSymbol`, `weightedComp`, `eq1_adjoint_fockKernel` |
| Section 2, Definitions 1–3 | [Basic.lean](Papers/arxiv_2606_25544/Basic.lean) | `IsConjugation`, `IsConjParams`, `conjJ`, `IsCSymmetric`, `IsSelfAdjointOp`, `IsNormalOp`, `commutant`, `def2_norm_adjoint_not_normal` |
| Section 2, Theorems 1–2 | [Basic.lean](Papers/arxiv_2606_25544/Basic.lean) | `theorem1_complexSymmetric_iff`, `eigenvecOmega`, `theorem2_eigenvectors`, `theorem2_eigenvectors_of_isCSymmetric` |
| Section 3, Lemmas 1–3 | [Commutant.lean](Papers/arxiv_2606_25544/Commutant.lean) | `lemma1_commutant_symbols_of_suff`, `lemma1_commutant_iff`, `lemma2_shared_fixed_point`, `lemma2_shared_fixed_point_unique`, `lemma3_identities` |
| Section 3, Theorem 3 (repaired) | [Commutant.lean](Papers/arxiv_2606_25544/Commutant.lean) | `isWeightedCompSymbol_of_commutant_form`, `theorem3_commutant_iff_of_params`, `theorem3_commutant_iff`, `theorem3_commutant_iff_of_norm_lt_one` |
| Section 4, Lemma 4 | [SelfAdjointNormal.lean](Papers/arxiv_2606_25544/SelfAdjointNormal.lean) | `lemma4_a_weightedComp_fockKernel`, `lemma4_a_adjoint_fockKernel`, `lemma4_b_mul_adjoint_fockKernel`, `lemma4_c_adjoint_mul_fockKernel`, `lemma4_kernel_formulas` |
| Section 4, Theorem 4 (repaired) | [SelfAdjointNormal.lean](Papers/arxiv_2606_25544/SelfAdjointNormal.lean) | `theorem4_selfAdjoint_iff`, `theorem4_normal_iff`, `theorem4_selfAdjoint_iff_of_nondegenerate`, `theorem4_normal_iff_of_nondegenerate`, `theorem4_commuting_selfAdjoint_normal` |
| Section 4, Example 1 (repaired) | [SelfAdjointNormal.lean](Papers/arxiv_2606_25544/SelfAdjointNormal.lean) | `example1_repaired` |
| Formalization notes counterexamples | [Errata.lean](Papers/arxiv_2606_25544/Errata.lean) | `erratum_lemma1_commutant_without_composition`, `erratum_theorem3_sign_forward`, `erratum_theorem3_sign_backward`, `erratum_theorem3_unbounded`, `erratum_theorem3_root_of_unity`, `erratum_theorem4_selfAdjoint_nonreal`, `erratum_theorem4_normal_degenerate`, `erratum_theorem4_normal_unbounded`, `erratum_example1_invalid_params`, `erratum_example1_unbounded_not_commuting` |
