# The Lagrange Inversion Theorem with Limited Smoothness

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author:** J. Thomas Beale (Department of Mathematics, Duke University)
- **Source:** *The Lagrange Inversion Theorem with Limited Smoothness*, `arXiv:2606.15329` (submitted 2026-06-23, updated 2026-06-25, `laginv2.tex`, CC BY 4.0)
- **Umbrella Module:** `Papers.arxiv_2606_15329` (`Papers/arxiv_2606_15329.lean`)
- **Axioms & Scope:** Complete, `sorry`-free formalization of all theorems and proofs in `laginv2.tex`, proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axiomatic pillars, no conditional hypotheses, and no omitted statements.

## Source & Attribution

- **Title**: *The Lagrange Inversion Theorem with Limited Smoothness*
- **Author(s)**: J. Thomas Beale
- **Copyright**: Copyright © 2026 J. Thomas Beale (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.15329 (`arXiv:2606.15329v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

1. **Complex analytic Lagrange inversion (`ComplexLagrangeInversion.lean`):**
   For a complex function $f$ analytic near $a \in \mathbb{C}$ with $f(a) = b$ and $f'(a) \neq 0$, there exist open disks $B_1 = B(a, r_1)$ and $B_2 = B(b, r_2)$ and a unique inverse $g : B_2 \to B_1$, analytic on $B_2$, satisfying $f(z) \neq b$ on $B_1 \setminus \{a\}$, analyticity of $\phi(z) = (z - a)/(f(z) - b)$ (with $\phi(a) = f'(a)^{-1}$) on $B_1$, and the convergent series expansion
   $$g(w) = a + \sum_{n=1}^{\infty} \frac{(w - b)^n}{n!} D^{n-1}\bigl[\phi(z)^n\bigr]_{z=a} \qquad (w \in B_2).$$
   The proof connects analytic substitution power series with formal Lagrange–Bürmann inversion (`PowerSeries.coeff_succ_lagrangeSeries`), and is validated on the Lambert $W$ specialization $f(z) = z e^{-z}$.

2. **Divided-difference smoothness and Taylor jet vanishing (`DSlopeSmoothness.lean`):**
   Using the integral representation $\mathrm{dslope}\, f\, a\, x = \int_0^1 f'(a + t(x - a))\, dt$ on convex open domains, $C^{N+1}$ regularity of $f$ implies $C^N$ regularity of $\mathrm{dslope}\, f\, a$, and hence of $\phi(x) = (\mathrm{dslope}\, f\, a\, x)^{-1}$ near $a$ whenever $f'(a) \neq 0$. A standalone Taylor lemma (`Papers.arxiv_2606_15329.Real.iteratedDeriv_eq_zero_of_isLittleO_pow`) shows that any $C^m$ function at $0$ of size $o(x^m)$ has all derivatives up to order $m$ equal to zero at $0$.

3. **Real $C^{N+1}$ Lagrange inversion (`LimitedSmoothnessInversion.lean`):**
   For $N \ge 1$ and $f : \mathbb{R} \to \mathbb{R}$ of class $C^{N+1}$ near $a$ with $f(a) = b$ and $f'(a) \neq 0$, translating to $(0, 0)$ reduces the problem to comparing $f$ against its order-$N$ Taylor polynomial $p$. Applying `Papers.arxiv_2606_15329.Complex.lagrange_inversion` to the complexified polynomial $p_{\mathbb{C}}$, bounding $|f^{-1}(y) - p^{-1}(y)| = O(|y|^{N+1})$ via the Mean Value Theorem, and equating derivatives up to order $N - 1$ of $\phi^n$ and $\psi^n$ via `Papers.arxiv_2606_15329.Real.iteratedDeriv_eq_zero_of_isLittleO_pow` establishes the bijective inverse $g \in C^{N+1}(J)$ together with
   $$g(y) - \left(a + \sum_{n=1}^N \frac{(y - b)^n}{n!} D^{n-1}\bigl[\phi(x)^n\bigr]_{x=a}\right) = O\bigl(|y - b|^{N+1}\bigr) \qquad (y \to b).$$
   Non-vacuity for arbitrarily high finite regularity is witnessed by $f(x) = x + \max(x, 0)^{N+2} \in C^{N+1}(\mathbb{R}) \setminus C^{N+2}(\mathbb{R})$ (`Papers.arxiv_2606_15329.Real.lagrange_inversion_limited_smoothness_nonanalytic_witness`).

## Source Correspondence

| Source location (`laginv2.tex`) | Lean declaration(s) | Coverage |
|:--- |:--- |:--- |
| Complex Lagrange theorem (`lines 49–57`) | `Papers.arxiv_2606_15329.Complex.lagrange_inversion`, `Papers.arxiv_2606_15329.Complex.lagrange_inversion_tsum`, `Papers.arxiv_2606_15329.Complex.lagrange_inversion_coeff` | Full theorem, `HasSum` and `tsum` forms, plus `Papers.arxiv_2606_15329.Complex.lagrange_inversion_lambert_witness` |
| Finite-smoothness Lagrange theorem (`lines 63–71`) & proof (`lines 75–103`) | `Papers.arxiv_2606_15329.Real.lagrange_inversion_limited_smoothness`, `Papers.arxiv_2606_15329.ContDiffOn.dslope_of_convex`, `Papers.arxiv_2606_15329.ContDiffAt.dslope`, `Papers.arxiv_2606_15329.Real.dslope_inv_eq_ite`, `Papers.arxiv_2606_15329.Real.iteratedDeriv_eq_zero_of_isLittleO_pow` | Exact interval bijection, inverse $C^{N+1}$ and $\phi \in C^N$ regularity, $O(\lvert y - b\rvert^{N+1})$ remainder, plus non-analytic $C^{N+1} \setminus C^{N+2}$ witness `Papers.arxiv_2606_15329.Real.lagrange_inversion_limited_smoothness_nonanalytic_witness` |

## Module Layout

- [`Papers/arxiv_2606_15329.lean`](Papers/arxiv_2606_15329/) — Umbrella module re-exporting all formalization submodules.
- [`DSlopeSmoothness.lean`](Papers/arxiv_2606_15329/DSlopeSmoothness.lean) — $C^N$ regularity of `dslope` from $C^{N+1}$ inputs and Taylor jet vanishing for $o(x^m)$ functions.
- [`ComplexLagrangeInversion.lean`](Papers/arxiv_2606_15329/ComplexLagrangeInversion.lean) — Complex analytic Lagrange inversion and Lambert $W$ specialization.
- [`LimitedSmoothnessInversion.lean`](Papers/arxiv_2606_15329/LimitedSmoothnessInversion.lean) — Real $C^{N+1}$ Lagrange inversion with $O(|y - b|^{N+1})$ remainder and non-analytic witness for every $N \ge 1$.

## Formalization Notes

None.

## Verification

From the repository root:

```bash
lake build
lake exe axioms --module Papers.arxiv_2606_15329
lake exe module-system PaperLib Papers
```
