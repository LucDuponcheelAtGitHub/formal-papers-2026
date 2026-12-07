# Hadamard Inverse Mapping Theorem for Certain Continuously Gâteaux Differentiable Mappings (`arXiv:2611.22939v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. Hamamdjiev and N. Zlateva, *"Hadamard inverse mapping theorem for certain continuously Gâteaux differentiable mappings"*.

## Formalization Notes

None.

All definitions, lemmas, propositions, theorems, and the Hilbert-space counterexample in `main_NNNMC.tex` (`arXiv:2611.22939v1`, Sections 1–5) are formalized directly as stated, using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All paper declarations live in namespace `Papers.arxiv_2611_22939`.

Routine formalization conventions (documented here for reference, not source discrepancies):
- In Lemma 2.2 (`lem:mu`), `Papers.arxiv_2611_22939.exists_eq_zero_of_lowerSemicontinuous` (in `ContGateaux.lean`) is stated for $\mu : X \to \mathbb{R}_{\ge 0} \cup \{\infty\}$ (`ℝ≥0∞`), where nonnegativity is automatic from the codomain.
- In Example 4.1 (`Example`), `Counterexample.lean` uses Lean's 0-indexed `ℕ` for `lp (fun _ : ℕ ↦ ℝ) 2` and restricts the counterexample sequence $\lambda_n e_n$ to `1 ≤ n` (`n ≥ 1`), preserving exact index correspondence with the paper's 1-indexed $e_n$ ($n \in \mathbb{N}_{\ge 1}$).

## Source & Attribution

- **Title**: Hadamard inverse mapping theorem for certain continuously Gâteaux differentiable mappings
- **Authors / Creators**: M. Hamamdjiev, N. Zlateva
- **Source Preprint**: [`arXiv:2611.22939v1`](https://arxiv.org/abs/2611.22939) (`https://arxiv.org/abs/2611.22939`, submitted 2026-11-17; compiled TeX entry `main_NNNMC.tex`)
- **Copyright**: Copyright © 2026 M. Hamamdjiev, N. Zlateva
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) (`https://creativecommons.org/licenses/by/4.0/`), legal code at [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranty (see CC BY 4.0 Section 5 disclaimer of warranties).
- **Adaptation / Modification Notice**: This Lean 4 formalization (including `Papers/arxiv_2611_22939.lean`, `Papers/arxiv_2611_22939/*.lean`, and `README.md`) is an AI-generated adapted work derived from the source preprint.
- **Non-Endorsement Notice**: Attribution does not imply endorsement by the authors or licensor.

## Scope

- **Scope**: Complete formalization of Sections 2–5 of `arXiv:2611.22939v1` (`main_NNNMC.tex`), covering right-sided directional derivatives, continuous Gâteaux differentiability ($C^1_G$), Hamilton's integral and local Lipschitz results, the uniform approximation lemma (Lemma 2.1, `lem:Approx`), the Ekeland-type zero-attainment lemma (Lemma 2.2, `lem:mu`), compact-set continuous right inverses (Proposition 3.1, `prop:RightInv`), global surjectivity (Theorem 3.2, `thm:surj`), the $\ell^2(\mathbb{N})$ non-injectivity counterexample (Example 4.1, `Example`), the local inverse mapping theorem (Theorem 4.2, `thm:local`), and the global Hadamard–Lévy inverse mapping theorem (Theorem 5.1, `thm:Main`), plus an explicit non-affine $\ell^2(\mathbb{N}, \mathbb{R})$ witness satisfying all hypotheses of Theorem 5.1 (`thm:Main`).
- **Entrypoint**: [`Papers/arxiv_2611_22939.lean`](Papers/arxiv_2611_22939/) (namespace `Papers.arxiv_2611_22939`).

## Module Structure

All declarations below are placed in `namespace Papers.arxiv_2611_22939`.

- [`ContGateaux.lean`](Papers/arxiv_2611_22939/ContGateaux.lean): Right-sided directional derivatives (`HasRightDirectionalDerivAt`, `rightDirectionalDeriv`), continuous Gâteaux differentiability (`IsContGateauxDiffOn`, `IsContGateauxDiff`), Hamilton's characterizations (`IsContGateauxDiffOn.hasGateauxDerivAt`, `IsContGateauxDiffOn.intervalIntegral_eq`, `IsContGateauxDiffOn.exists_norm_gateauxDeriv_le_and_lipschitzOn`), `IsContGateauxDiff.exists_tendsto_approx_le` (Lemma 2.1), and `exists_eq_zero_of_lowerSemicontinuous` (Lemma 2.2).
- [`RightInverse.lean`](Papers/arxiv_2611_22939/RightInverse.lean): Existence of continuous right inverses on compact sets (`IsContGateauxDiff.exists_continuous_rightInverse_on_compact`, Proposition 3.1) via Ekeland-type zero attainment and Dugundji's extension theorem, and global surjectivity (`IsContGateauxDiff.surjective`, Theorem 3.2).
- [`Counterexample.lean`](Papers/arxiv_2611_22939/Counterexample.lean): Construction of $\varphi$ and $f(x) = x - \varphi(x)$ on $\ell^2(\mathbb{N}, \mathbb{R})$ (`HilbertSeq`), proving $f \in C^1_G$, $f'(0) = \mathrm{Id}$, and failure of local injectivity near $0$ (Example 4.1).
- [`LocalInverse.lean`](Papers/arxiv_2611_22939/LocalInverse.lean): Local bi-Lipschitz homeomorphism and $C^1_G$ inverse mapping theorem (`local_inverse_of_gateauxDeriv`, Theorem 4.2).
- [`Main.lean`](Papers/arxiv_2611_22939/Main.lean): Global $C^1_G$ Hadamard–Lévy inverse mapping theorem (`IsContGateauxDiff.hadamard_inverse`, Theorem 5.1) and explicit non-affine `HilbertSeq` witness (`hadamardWitness`, `hadamard_inverse_hilbertSeq_witness`).

## Source Correspondence

All Lean declarations below reside in `namespace Papers.arxiv_2611_22939`. Equation numbers `(s.k)` in `main_NNNMC.tex` use a separate counter from theorem/lemma/proposition/example numbers `s.k` within each section.

| Source item (`main_NNNMC.tex`) | Lean declaration(s) | Module | Summary |
|:--- |:--- |:--- |:--- |
| Section 2, Equation (2.1) (`dir_der`) | `HasRightDirectionalDerivAt`, `rightDirectionalDeriv` | `ContGateaux` | Right-sided directional derivative $\lim_{t \downarrow 0} t^{-1}(f(x+th)-f(x))$ |
| Section 2, $C^1_G$ definition (`sec:prelim`) | `IsContGateauxDiffOn`, `IsContGateauxDiff` | `ContGateaux` | Continuity on open $U$ and joint continuity of $f'(\cdot,\cdot)$ on $U \times X$ |
| Section 2, Hamilton (`sec:prelim`) | `IsContGateauxDiffOn.hasGateauxDerivAt`, `isContGateauxDiffOn_iff_gateauxDeriv` | `ContGateaux` | $C^1_G$ implies Gâteaux differentiability at every point |
| Section 2, Equation (2.2) (`int2`) | `IsContGateauxDiffOn.intervalIntegral_eq`, `IsContGateauxDiff.intervalIntegral_eq` | `ContGateaux` | Segment integral formula $f(x+th)-f(x) = t \int_0^1 f'(x+uth)h\,du$ |
| Section 2, Hamilton Thm 5.1.1 (`sec:prelim`) | `IsContGateauxDiffOn.exists_norm_gateauxDeriv_le_and_lipschitzOn` | `ContGateaux` | Local boundedness of $f'(x)$ and local Lipschitz continuity |
| Lemma 2.1 (`lem:Approx`) | `IsContGateauxDiff.exists_tendsto_approx_le` | `ContGateaux` | Uniform directional approximation on compact $K$ and finite-dimensional $E$ |
| Lemma 2.2 (`lem:mu`) | `exists_eq_zero_of_lowerSemicontinuous` | `ContGateaux` | Ekeland-type zero-attainment lemma for l.s.c. $\mu : X \to \mathbb{R}_{\ge 0} \cup \{\infty\}$ |
| Proposition 3.1 (`prop:RightInv`) | `IsContGateauxDiff.exists_continuous_rightInverse_on_compact` | `RightInverse` | Global continuous right inverse on compact $\mathcal{K}$ (with $g(0)=0$ if $0 \in \mathcal{K}, f(0)=0$) |
| Theorem 3.2 (`thm:surj`) | `IsContGateauxDiff.surjective` | `RightInverse` | Global surjectivity under the Hadamard–Lévy condition |
| Example 4.1 (`Example`), Equations (4.1)–(4.2) (`eq:phi-prime-zero`, `eq:phi-fixed`) | `examplePhi`, `exampleCounterexample`, `isContGateauxDiff_exampleCounterexample`, `gateauxDeriv_exampleCounterexample_zero`, `exampleCounterexample_fixed`, `not_injOn_nhds_exampleCounterexample_zero` | `Counterexample` | $C^1_G$ map on $\ell^2(\mathbb{N}, \mathbb{R})$ with $f'(0)=\mathrm{Id}$ failing local injectivity at $0$ |
| Theorem 4.2 (`thm:local`), Equation (4.3) (`loc`) | `local_inverse_of_gateauxDeriv` | `LocalInverse` | Local bi-Lipschitz homeomorphism and $C^1_G$ inverse under controlled derivative oscillation |
| Theorem 5.1 (`thm:Main`) | `IsContGateauxDiff.hadamard_inverse` | `Main` | Global $C^1_G$ $M$-Lipschitz inverse under Hadamard–Lévy and local oscillation hypotheses |
