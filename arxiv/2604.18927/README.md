# Hyper Relative Differential Operators on Lie Algebras (`arXiv:2604.18927v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Sofiane Bouarroudj, Jiefeng Liu, and Liwen Zhang, *Hyper relative differential operators on Lie algebras*, `arXiv:2604.18927v1` (`Hyper-differential-operators0120-2.tex`).

All environment numbers below refer to the compiled `amsart` numbering of `arXiv:2604.18927v1` (where definitions, propositions, theorems, corollaries, remarks, and examples share a single `[thm]` counter within each section).

---

### 1. Example 2.4(i) (`Hyper-differential-operators0120-2.tex`, line 371)

- **Compiled statement**: In Section 2, Example 2.4(i) states:
  > *"There is no 2-dimensional pre-Lie algebra admitting a Hessian structure."*
- **Observation**: The $n = 2$ member $I_2$ of the real left pre-Lie family $I_n$ appearing in Example 2.4(ii), with basis $\{e_1, e_2\}$ and multiplication
  $$e_1 \cdot e_1 = 2 e_1, \qquad e_1 \cdot e_2 = e_2, \qquad e_2 \cdot e_1 = 0, \qquad e_2 \cdot e_2 = e_1,$$
  is a $2$-dimensional non-abelian left pre-Lie algebra ($[e_1, e_2] = e_2 \neq 0$) over $\mathbb{R}$ (and over any field $K$ with $\mathrm{char}(K) \neq 2$), and the symmetric nondegenerate bilinear form
  $$\mathscr{B} = 2 e_1^* \otimes e_1^* + e_2^* \otimes e_2^*$$
  satisfies the Hessian cocycle identity $\mathscr{B}(x \cdot y, z) - \mathscr{B}(x, y \cdot z) = \mathscr{B}(y \cdot x, z) - \mathscr{B}(y, x \cdot z)$ for all $x, y, z \in I_2$.
- **Lean counterexample**: `Papers.arxiv_2604_18927.exists_two_dim_real_preLie_hessian` (and `isHessianStructure_preLieI2HessianForm` over any field $K$ with $(2 : K) \neq 0$) in [`HessianExamples.lean`](Papers/arxiv_2604_18927/HessianExamples.lean), alongside the verified positive and negative 4-dimensional items Example 2.4(ii)–(iv) (`PreLieI4`, `PreLieB4`, and `PreLieA4`).

---

### 2. Proposition 2.10(iv) (`\label{pro:pro2.8}`, lines 558–559)

- **Compiled statement**: Note that `\label{pro:pro2.8}` compiles as **Proposition 2.10** in Section 2. Item (iv) states that for an $\varepsilon$-hyper relative differential operator $(d_1, d_2, d_3)$ and any $i \neq j$ in $\mathbb{Z}_3$, where $S_k = d_{k+1} \circ d_{k-1}^{-1}$,
  $$S_i \circ S_j = \varepsilon_1 \varepsilon_2 \varepsilon_3\, S_j \circ S_i = \begin{cases} \varepsilon_i \varepsilon_{i+1}\, S_{i-1}, & j = i + 1, \\ \varepsilon_{i+1}\, S_{i+1}, & j = i - 1. \end{cases}$$
- **Observation**: Using the definitions $S_i = d_{i+1} \circ d_{i-1}^{-1}$ and Proposition 2.9(i)–(ii), the composition for $j = i + 1$ is
  $$S_i \circ S_{i+1} = (d_{i+1} \circ d_{i-1}^{-1}) \circ (d_{i-1} \circ d_i^{-1}) = d_{i+1} \circ d_i^{-1},$$
  whereas $S_{i-1} = d_i \circ d_{i+1}^{-1}$, so $S_{i-1}^2 = \varepsilon_{i-1} \mathrm{id}_V$ gives $d_{i+1} \circ d_i^{-1} = S_{i-1}^{-1} = \varepsilon_{i-1} S_{i-1}$ (rather than $\varepsilon_i \varepsilon_{i+1}\, S_{i-1}$). Similarly, for $j = i - 1$,
  $$S_i \circ S_{i-1} = (d_{i+1} \circ d_{i-1}^{-1}) \circ (d_i \circ d_{i+1}^{-1}) = \varepsilon_i \varepsilon_{i-1} S_{i+1}$$
  (rather than $\varepsilon_{i+1}\, S_{i+1}$). That is, the compiled statement repeats the $\varepsilon_i \varepsilon_{i+1}$ and $\varepsilon_{i+1}$ prefactors from Proposition 2.10(iii) ($N_i \circ N_j$), writing $\varepsilon_{i+1}$ in place of $\varepsilon_{i-1}$ in both branches. Since $\varepsilon_i \varepsilon_{i+1} = (\varepsilon_1 \varepsilon_2 \varepsilon_3)\varepsilon_{i-1}$ and $\varepsilon_{i+1} = (\varepsilon_1 \varepsilon_2 \varepsilon_3)\varepsilon_i \varepsilon_{i-1}$, the compiled and repaired prefactors coincide when $\varepsilon_1 \varepsilon_2 \varepsilon_3 = 1$ and differ by a factor of $-1$ whenever $\varepsilon_1 \varepsilon_2 \varepsilon_3 = -1$ (for instance, in compiled Example 2.7 at $i = 1, j = 2$ with $\varepsilon = (1, 1, -1)$, $S_1 \circ S_2 = \varepsilon_3 S_3 = -S_3 \neq \varepsilon_1 \varepsilon_2 S_3 = +S_3$).
- **Counterexample and formalization**:
  - Counterexample on compiled Example 2.7 (`SolvableLie4 ℝ`): `Papers.arxiv_2604_18927.solvableLie4_not_literal_dualNijOp_comp_add_one` in [`HyperExamples.lean`](Papers/arxiv_2604_18927/HyperExamples.lean).
  - Amended identities: `Papers.arxiv_2604_18927.IsHyperRDO.dualNijOp_comp_dualNijOp_add_one`, `IsHyperRDO.dualNijOp_comp_dualNijOp_sub_one`, and `IsHyperRDO.dualNijOp_comp_dualNijOp_of_ne` in [`Basic.lean`](Papers/arxiv_2604_18927/Basic.lean).

---

### 3. Definition 5.14 and Theorem 5.15 (`\label{thm:sym}`, lines 1130–1133 and 1150–1173)

- **Compiled statement**: Definition 5.14 defines an *$\varepsilon$-hyper differential operator on a pre-Lie algebra $\mathfrak{g}$* as a triple $(d_1, d_2, d_3)$ of invertible derivations of the pre-Lie algebra $\mathfrak{g}$ forming an $\varepsilon$-hyper relative differential operator with respect to the regular representation $(\mathfrak{g}; L)$ (where $L_x y = x \cdot y$). Theorem 5.15 then states that for $\omega$-symmetric endomorphisms $d_i$ of a pre-Lie algebra $(\mathfrak{g}, \omega)$ equipped with a nondegenerate invariant skew-symmetric form $\omega$, $(d_1, d_2, d_3)$ is an $\varepsilon$-hyper differential operator on $\mathfrak{g}$ if and only if $(\mathscr{B}_1, \mathscr{B}_2, \mathscr{B}_3)$ with $\mathscr{B}_i(x, y) = \omega(d_i(x), y)$ is an $\varepsilon$-hyper Hessian structure.
- **Observation**: A linear map $d : \mathfrak{g} \to \mathfrak{g}$ is a relative differential operator on the sub-adjacent Lie algebra $\mathfrak{g}^c$ with respect to the regular representation $(\mathfrak{g}; L)$ if and only if $d([x, y]) = x \cdot d(y) - y \cdot d(x)$, whereas a pre-Lie derivation satisfies $d(x \cdot y) = d(x) \cdot y + x \cdot d(y)$, hence $d([x, y]) = [d(x), y] + [x, d(y)]$, which is the relative differential operator condition for the **adjoint** representation $(\mathfrak{g}^c; \mathrm{ad})$. For a general pre-Lie derivation, the two right-hand sides differ by $d(x) \cdot y - d(y) \cdot x$. Indeed, the authors' own proof of Theorem 5.15 (lines 1159 and 1165) checks the Lie derivation identity $d_i[x, y] = [d_i(x), y] + [x, d_i(y)]$ on $\mathfrak{g}^c$ rather than the regular-representation identity.
- **Counterexample and formalization**:
  - Literal regular-representation predicate: `Papers.arxiv_2604_18927.IsLiteralPreLieHyperDiffOp` in [`PreLieHyperDiffOp.lean`](Papers/arxiv_2604_18927/PreLieHyperDiffOp.lean).
  - Counterexample to the converse of Theorem 5.15 under `IsLiteralPreLieHyperDiffOp`: `Papers.arxiv_2604_18927.chuNilpotentPreLie6_counterexample` in [`HyperExamples.lean`](Papers/arxiv_2604_18927/HyperExamples.lean) constructs a $6$-dimensional $2$-step nilpotent real pre-Lie algebra `ChuNilpotentPreLie6` with an invariant nondegenerate alternating form $\omega$ and three pairwise linearly independent invertible $\omega$-symmetric pre-Lie derivations $(d_1, d_2, d_3)$ inducing a $(1, 1, 1)$-hyper Hessian structure while $\neg\,\mathrm{IsLiteralPreLieHyperDiffOp}\,(1, 1, 1)\,(d_1, d_2, d_3)$.
  - Repaired adjoint-representation definition and equivalences: `Papers.arxiv_2604_18927.IsPreLieHyperDiffOp`, `IsPreLieHyperDiffOpEnd`, `isPreLieHyperDiffOp_iff_isHyperHessianWith`, `isPreLieHyperDiffOp_iff_isHyperHessian`, `isPreLieHyperDiffOpEnd_iff_isHyperHessian`, and Corollary 5.16 (`isPreLieHyperDiffOp_neg_one_iff_isHyperAntiKahlerStructure` and `isPreLieHyperDiffOp_stdParaEps_iff_isParaHyperAntiKahlerStructure`) in [`PreLieHyperDiffOp.lean`](Papers/arxiv_2604_18927/PreLieHyperDiffOp.lean).

## Source & Attribution

- **Title**: *Hyper relative differential operators on Lie algebras*
- **Author(s)**: Sofiane Bouarroudj, Jiefeng Liu, Liwen Zhang
- **Copyright**: Copyright © 2026 Sofiane Bouarroudj, Jiefeng Liu, Liwen Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.18927 (`arXiv:2604.18927v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the compiled definitions, propositions, theorems, corollaries, remarks, and examples of `arXiv:2604.18927v1` (`Hyper-differential-operators0120-2.tex`) inside `namespace Papers.arxiv_2604_18927` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms or unproved conjecture hypotheses.

Three statement discrepancies in the compiled preprint (`arXiv:2604.18927v1`) are documented in `## Formalization Notes` together with compiling counterexamples on non-abelian Lie and pre-Lie algebras and sharp amended theorems:

1. **Example 2.4(i)** (line 371): states that no $2$-dimensional pre-Lie algebra admits a Hessian structure; `HessianExamples.lean` exhibits a Hessian structure on the $2$-dimensional non-abelian real pre-Lie algebra $I_2$.
2. **Proposition 2.10(iv)** (`\label{pro:pro2.8}`, lines 558–559): writes $\varepsilon_i \varepsilon_{i+1}\, S_{i-1}$ ($j = i + 1$) and $\varepsilon_{i+1}\, S_{i+1}$ ($j = i - 1$) — using $\varepsilon_{i+1}$ in place of $\varepsilon_{i-1}$ in both branches, which differs by $-1$ whenever $\varepsilon_1 \varepsilon_2 \varepsilon_3 = -1$; `HyperExamples.lean` refutes the literal $j = i + 1$ prefactor on Example 2.7 (`SolvableLie4 ℝ`), and `Basic.lean` proves the amended identities $S_i \circ S_{i+1} = \varepsilon_{i-1} S_{i-1}$ and $S_i \circ S_{i-1} = \varepsilon_i \varepsilon_{i-1} S_{i+1}$.
3. **Definition 5.14 and Theorem 5.15** (`\label{thm:sym}`, lines 1130–1133 and 1150–1173): Definition 5.14 specifies the regular representation $(\mathfrak{g}; L)$ rather than the adjoint representation $(\mathfrak{g}^c; \mathrm{ad})$ of the sub-adjacent Lie algebra; `HyperExamples.lean` refutes the converse of Theorem 5.15 under the regular-representation wording, and `PreLieHyperDiffOp.lean` proves Theorem 5.15 and Corollary 5.16 for pre-Lie derivations in the adjoint representation $(\mathfrak{g}^c; \mathrm{ad})$ matching the proof in the preprint.

Where the paper works implicitly over fields of characteristic zero (Section 4.1 and Section 5), general commutative-ring formulations make $2$-regularity (`IsSMulRegular V (2 : ℕ)` or `IsSMulRegular R (2 : ℕ)`) explicit alongside finite-dimensional field specializations (`(2 : K) ≠ 0`). Two passages inside `\emptycomment{...}` macros in the TeX source (lines 748–758 and 923–935) produce no compiled output and are excluded.

## Module Structure

- [`Defs.lean`](Papers/arxiv_2604_18927/Defs.lean): Section 2 core definitions — relative differential operators (`IsRelativeDiffOp`), inner relative differential operators (`innerRelativeDiffOp`), symplectic and Hessian structures (`IsSymplecticStructure`, `IsHessianStructure`, `sympFlat`, `CoregularDual`, `RegularModule`, `hessFlat`, `hessToDual`), Nijenhuis operators and deformed brackets (`IsNijenhuisOp`, `deformedBracket`, `IsComplexOp`, `IsParaComplexOp`), and $\varepsilon$-hyper relative differential operators (`nijOp`, `dualNijOp`, `hFlat`, `hFlatInv`, `IsHyperRDO`).
- [`Basic.lean`](Papers/arxiv_2604_18927/Basic.lean): Section 2 results — derivation and Kupershmidt $\mathcal{O}$-operator bridges, Whitehead vanishing and nonexistence of invertible relative differential operators on characteristic-zero Killing Lie algebras, symplectic and Hessian relative differential operator characterizations (Propositions 2.2 and 2.5, Example 2.3), Nijenhuis integrability of $N_i$ (Proposition 2.8), properties of $h^\flat$ (Proposition 2.9), and all six cyclic operator identities (Proposition 2.10).
- [`DualNijenhuis.lean`](Papers/arxiv_2604_18927/DualNijenhuis.lean): Section 3.1 and Section 3.2 dual-Nijenhuis pairs — KD-structures (Definition 3.1, Proposition 3.2), DN-structures and their power hierarchy (Definition 3.3, Proposition 3.4), equivalence of KD- and DN-structures (Proposition 3.5), KD/DN structures induced by $\varepsilon$-hyper relative differential operators (Theorem 3.6), and dual-Nijenhuis pairs (`IsDualNijenhuisPair`, `DualNijModule`).
- [`Compatible.lean`](Papers/arxiv_2604_18927/Compatible.lean): Section 3.2 compatible $\mathcal{O}$-operators — KN-structures (Definition 3.7, Proposition 3.8 `\label{pro:TS1}`), compatible Kupershmidt $\mathcal{O}$-operators and their hierarchy (Definition 3.9, Proposition 3.10 `\label{pro:hierarchy}`), KD-to-KN bridge (Proposition 3.11), and compatible $\mathcal{O}$-operators induced by $\varepsilon$-hyper relative differential operators (Theorem 3.12 `\label{thm:hyper-KN}` and Corollary 3.13).
- [`Cases.lean`](Papers/arxiv_2604_18927/Cases.lean): Section 4 — compatible structures in the $\varepsilon_1 \varepsilon_2 \varepsilon_3 = 1$ case (Propositions 4.1 and 4.4, Corollaries 4.2, 4.3, 4.5, and 4.6) and characterization of strict and para-hyper relative differential operators ($\varepsilon_1 \varepsilon_2 \varepsilon_3 = -1$, Definition 4.7 and Theorem 4.8 `\label{thm:equivalence}`).
- [`HyperSymplectic.lean`](Papers/arxiv_2604_18927/HyperSymplectic.lean): Section 5.1 (first half) — $\varepsilon$-hyper symplectic structures (Definition 5.1), Hermitian, para-Hermitian, hyper-Kähler, and para-hyper-Kähler structures on Lie algebras (Definition 5.2, Remark 5.3), and their equivalence (Proposition 5.4).
- [`HyperDiffOp.lean`](Papers/arxiv_2604_18927/HyperDiffOp.lean): Section 5.1 (second half) — $\varepsilon$-hyper differential operators on Lie algebras (Definition 5.5), coadjoint invariance of $B^\sharp$ (Equation (19)), equivalence on quadratic Lie algebras (Theorem 5.6), and hyper-Kähler / para-hyper-Kähler characterizations (Corollary 5.7).
- [`HyperHessian.lean`](Papers/arxiv_2604_18927/HyperHessian.lean): Section 5.2 (first half) — $\varepsilon$-hyper Hessian structures (Definition 5.8), anti-Hermitian, para-anti-Hermitian, hyper anti-Kähler, and para-hyper anti-Kähler structures on pre-Lie algebras (Definitions 5.10 and 5.12), and their equivalence (Proposition 5.13).
- [`PreLieHyperDiffOp.lean`](Papers/arxiv_2604_18927/PreLieHyperDiffOp.lean): Section 5.2 (second half) — pre-Lie derivations, $\varepsilon$-hyper differential operators on pre-Lie algebras (Definition 5.14), invariant skew-symmetric pre-Lie forms and intertwining identities (Equation (24)), equivalence with $\varepsilon$-hyper Hessian structures (Theorem 5.15), and hyper / para-hyper anti-Kähler characterizations (Corollary 5.16).
- [`HessianExamples.lean`](Papers/arxiv_2604_18927/HessianExamples.lean): Compiled Example 2.4(i)–(iv), including the $2$-dimensional Hessian pre-Lie algebra $I_2$, $I_4$, nonexistence on $B_4$, and the parameterized family $A_4(\alpha_1, \alpha_2)$.
- [`HyperExamples.lean`](Papers/arxiv_2604_18927/HyperExamples.lean): Compiled Examples 2.7 (`SolvableLie4`), 5.9 (`ComplexRotPreLie4`), and 5.11 (`NilpotentSympLie4`), the $6$-dimensional quadratic Lie algebra witness `FreeNilpotentLie6` ($\mathfrak{f}_{3,2}$), and the counterexamples on `SolvableLie4 ℝ` and `ChuNilpotentPreLie6`.
- [`AntiKahlerExamples.lean`](Papers/arxiv_2604_18927/AntiKahlerExamples.lean): Non-abelian $6$-dimensional pre-Lie witnesses (`HyperbolicPreLie6`) for hyper anti-Kähler and para-hyper anti-Kähler structures.

## Shared Foundations Reused

- **Mathlib**: `LieRing`, `LieAlgebra`, `LieModule`, `LieDerivation`, `LinearMap.BilinForm` (`IsAlt`, `IsSymm`, `Nondegenerate`, `IsSkewAdjoint`, `lieInvariant`, `toDual`), `Module.Dual` coadjoint Lie module, Killing forms and Cartan's criterion.
- **TauCeti**: `TauCeti.Algebra.Lie.Killing` and `TauCeti.Algebra.Lie.Whitehead` (first Whitehead lemma for Killing Lie algebras).
- **PaperLib**: `LieModule.IsKupershmidtOOperator` (`PaperLib.Algebra.KupershmidtOperator.SemidirectProduct`), `LeftPreLieRing` / `LeftPreLieAlgebra` / `BilinAlg` / `BilinLie` (`PaperLib.Algebra.NonAssoc.LeftSymmetric`), `LinearMap.nijenhuisTorsion` / `IsSymplecticLieAlgebra` / `IsPseudoRiemannianLieAlgebra` / `IsComplexLieStructure` / `IsParaComplexLieStructure` / `IsComplexProductLieStructure` / `IsChuProduct` (`PaperLib.Geometry.Lie.ComplexProduct`), and `LieModule.IsRelativeDiffOp` / `innerRelativeDiffOp` / `LieAlgebra.IsSymplecticStructure` / `sympFlat` / `LeftPreLieAlgebra.CoregularDual` / `RegularModule` / `IsHessianStructure` / `hessFlat` / `hessToDual` / `LieAlgebra.IsNijenhuisOp` / `deformedBracket` / `IsComplexOp` / `IsParaComplexOp` (`PaperLib.Geometry.Lie.CoregularDual.Basic`).
