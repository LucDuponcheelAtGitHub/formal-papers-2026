# Meeting Solomon Marcus (`arXiv:2605.18061v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Florin Felix Nichita, *Meeting Solomon Marcus* (`arXiv:2605.18061v1`).

## Formalization Notes

The notes below record two factual discrepancies identified in `Solomon4.tex` (`arXiv:2605.18061v1`) during formalization, together with their exact amended forms and compiling counterexamples.

### 1. Entry $(2, 1)$ in the $9$-Term Matrix Sum Example (Section 2, lines 404–421)

- **Source statement**: For
  $$A = \begin{pmatrix} 1 & -2 \\ -1 & 3 \end{pmatrix},$$
  `Solomon4.tex` (lines 416–421) prints
  $$\sum_{k=1}^{9} A^k = 265 \begin{pmatrix} 153 & -418 \\ -208 & 571 \end{pmatrix}.$$
- **Note**: Using $A^2 = \begin{pmatrix} 3 & -8 \\ -4 & 11 \end{pmatrix}$ and $A^3 = \begin{pmatrix} 11 & -30 \\ -15 & 41 \end{pmatrix}$, we have $(\mathrm{tr}(A) + 1)(\mathrm{tr}(A^3) + 1) = 5 \cdot 53 = 265$ and
  $$A^5 = A^2 A^3 = \begin{pmatrix} 3 & -8 \\ -4 & 11 \end{pmatrix} \begin{pmatrix} 11 & -30 \\ -15 & 41 \end{pmatrix} = \begin{pmatrix} 153 & -418 \\ -209 & 571 \end{pmatrix},$$
  whose $(2, 1)$ entry is $(-4)\cdot 11 + 11 \cdot (-15) = -209$ (note $\det(A^5) = 153 \cdot 571 - (-418)(-209) = 1$, whereas $153 \cdot 571 - (-418)(-208) = 419 \neq 1$).
- **Formalized repair & counterexample**: `Papers.arxiv_2605_18061.sum_Icc_nine_hyperbolicExMat` in `Papers/arxiv_2605_18061/Series.lean` proves the exact identity with $(2, 1)$ entry `-209`, and `Papers.arxiv_2605_18061.errata_hyperbolicExMat_nine_ne` proves the inequality against `-208`.

### 2. Trigonometric Identities Repeated for General Weak Racks (Section 3.2, lines 625–633)

- **Source statement**: After defining a weak rack $(S, \cdot, \diamond)$ by the three axioms $a \cdot (b \cdot c) = (a \cdot b) \cdot (a \cdot c)$, $(a \cdot b) \diamond a = a \cdot (b \diamond a)$, and $(c \diamond b) \diamond a = (c \diamond a) \diamond (b \diamond a)$, `Solomon4.tex` (lines 625–637) repeats all seven trigonometric equations from Section 3.1:
  $$\cos \Pi = U, \quad \sin \Pi = O, \quad \cos(xy) = \cos x \cos y, \quad \cos(x \diamond y) = \cos x \diamond \cos y,$$
  $$\sin(xy) = \sin x \sin y, \quad \sin(x \diamond y) = \sin x \diamond \sin y, \quad \sin(\cos x) = \cos(\sin x).$$
- **Note**: In a general weak rack, $\cos \Pi = U$, $\cos(xy) = \cos x \cos y$, $\sin(x \diamond y) = \sin x \diamond \sin y$, and $\sin(\cos x) = \cos(\sin x)$ hold identically from the weak-rack axioms, whereas $\sin \Pi = O$, $\cos(x \diamond y) = \cos x \diamond \cos y$, and $\sin(xy) = \sin x \sin y$ depend on the full rack cancellation laws $(a \cdot b) \diamond a = b$ and $a \cdot (b \diamond a) = b$ and fail in general weak racks. Specifically, on the two-element Boolean-algebra weak rack $(\mathrm{Bool}, \Rightarrow, \setminus)$ from Remark 3.5 (`Solomon4.tex`, line 611):
  - For $e = O = \mathrm{true}$, $\Pi = \mathrm{true} \Rightarrow \mathrm{true} = \mathrm{true}$, so $\sin \Pi = \mathrm{true} \setminus \mathrm{true} = \mathrm{false} \neq \mathrm{true} = O$.
  - For $e = x = y = \mathrm{false}$, $\cos(x \diamond y) = \mathrm{false} \Rightarrow (\mathrm{false} \setminus \mathrm{false}) = \mathrm{true}$, whereas $\cos x \diamond \cos y = \mathrm{true} \setminus \mathrm{true} = \mathrm{false}$.
  - For $e = x = y = \mathrm{true}$, $\sin(xy) = (\mathrm{true} \Rightarrow \mathrm{true}) \setminus \mathrm{true} = \mathrm{false}$, whereas $\sin x \sin y = \mathrm{false} \Rightarrow \mathrm{false} = \mathrm{true}$.
- **Formalized repair & counterexamples**: `Papers.arxiv_2605_18061.weakRackCos_weakRackPi`, `weakRackCos_wmul`, `weakRackSin_wdiamond`, and `weakRackSin_weakRackCos` in `Papers/arxiv_2605_18061/RackTrigonometry.lean` prove the four valid weak-rack identities, while `errata_weakRack_sin_pi_ne`, `errata_weakRack_cos_diamond_ne`, and `errata_weakRack_sin_mul_ne` formalize the three counterexamples on `boolImplDiffWeakRack Bool`.

## Source & Attribution

- **Title**: *Meeting Solomon Marcus*
- **Author(s)**: Florin Felix Nichita
- **Copyright**: Copyright © 2026 Florin Felix Nichita (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.18061 (`arXiv:2605.18061v1`); arXiv math.HO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, and examples from Sections 2 and 3 of `arXiv:2605.18061v1` (`Solomon4.tex`) are formalized inside `namespace Papers.arxiv_2605_18061` on canonical `Mathlib` (`Matrix`, `Rack`, `Quandle.Conj`, `ShelfHom`, `BooleanAlgebra`, `DistribLattice`, `Complex`) and `PaperLib` (`YangBaxter.map12`, `YangBaxter.map23`) carriers, and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two minor arithmetic/statement discrepancies in `arXiv:2605.18061v1` are documented and accompanied by compiling counterexamples; see `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2605_18061/Series.lean` — Section 2: $2 \times 2$ Cayley–Hamilton identity (`cayley_hamilton_fin2`), closed-form matrix power sums $\sum_{k=1}^{3^n} A^k$ for $A \in M_2(\mathbb{R})$ with $\det(A) = 1$ (`sum_Icc_three_pow`, `sum_Icc_nine_pow`, `sum_Icc_twentySeven_pow`, `sum_Icc_three_pow_general`), unipotent and diagonal $n=4$ examples (`sum_Icc_eightyOne_unipotentMat`, `sum_Icc_eightyOne_diagTwoMat`), and the $n=2$ hyperbolic matrix evaluation (`sum_Icc_nine_hyperbolicExMat`, `errata_hyperbolicExMat_nine_ne`).
- `Papers/arxiv_2605_18061/RackTrigonometry.lean` — Sections 3.1–3.2: two-operation rack presentation (`rackOfTwoOps`), group conjugation rack identities (`conj_mul_eq`, `conj_diamond_eq`), rack trigonometry (`rackCos`, `rackSin`, `rackPi`, `rackUnit`, and their 8 algebraic and fundamental identities), the induced trigonometric rack (`trigRack`), weak racks (`WeakRack`) with Boolean-algebra and distributive-lattice realizations (`boolImplDiffWeakRack`, `supInfWeakRack`), and weak-rack trigonometry (`weakRackCos_weakRackPi`, `weakRackCos_wmul`, `weakRackSin_wdiamond`, `weakRackSin_weakRackCos`, plus counterexamples `errata_weakRack_sin_pi_ne`, `errata_weakRack_cos_diamond_ne`, `errata_weakRack_sin_mul_ne`).
- `Papers/arxiv_2605_18061/RackEulerYangBaxter.lean` — Section 3.3: dual racks (`DualRack`, `dualWeakRack`), the self-dual projection rack (`sndRack`, `sndRack_self_dual`), product racks with duals (`prodDualBox`), the exponential map $\exp_a$ (`rackExp`, `rackExp_prodDualBox`), the diagonal rack morphism (`diagShelfHom`), the Euler formula and Euler identity in racks (`rack_euler_formula`, `rack_euler_identity`), classical complex Euler formula bridge (`classical_euler_formula`, `classical_euler_identity`), hyperbolic rack maps (`rackCosh`, `rackSinh`, `rack_hyperbolic_euler_formula`), and Quantum Yang–Baxter solutions and Yang–Baxter systems (`isQuantumYBESolution_rackExp`, `isQuantumYBESolution_rackCosh`, `isQuantumYBESolution_rackSinh`, `isTwoYangBaxterSystem_rackLeftQYBE_rackExp`, `isYangBaxterSystem_rackLeftQYBE_rackExp_rackRightQYBE`).
