# Non-Archimedean Massera–Schäffer–Maligranda–Pečarić–Rajić Inequality

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **K. Mahesh Krishna**, *Non-Archimedean Massera-Schaffer-Maligranda-Pecaric-Rajic Inequality* (`arXiv:2606.01740v1`, 2026-06-01).

## Source & Attribution

- **Title**: *Non-Archimedean Massera-Schaffer-Maligranda-Pecaric-Rajic Inequality*
- **Author(s)**: K. Mahesh Krishna
- **Copyright**: Copyright © 2026 K. Mahesh Krishna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.01740 (`arXiv:2606.01740v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, theorem, numbered inequality, and proof from `MASSERA-SCHAFFER-MALIGRANDA.tex` (`arXiv:2606.01740v1`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero imported megatheorems, and zero conditional open-conjecture hypotheses:

- **Section 1 (Introduction — Classical Normed Linear Spaces)**: Formalizes the Clarkson angle $\alpha[x, y] = \|\|x\|^{-1} x - \|y\|^{-1} y\|$ on real seminormed and normed spaces (which automatically encompasses complex normed spaces by restriction of scalars), its compatibility with `NormedSpace.normalize` and Maligranda's $p$-angular distance at $p = 0$, the Massera–Schäffer inequality, Maligranda's sharper bound (Theorem 1.1), the Dunkl–Williams inequality and its comparison against Massera–Schäffer, and the Pečarić–Rajić $n$-vector inequality (Theorem 1.2) over nonempty `Finset`s, `Fin n` ($0 < n$), and `Finset.Icc 1 n` ($1 \le n$).
- **Section 2 (Non-Archimedean Massera–Schäffer–Maligranda–Pečarić–Rajić Inequality)**: Models non-Archimedean valued fields $\mathbb{K}$ and non-Archimedean linear spaces $\mathcal{X}$ over $\mathbb{K}$ via Mathlib's `NormedField`, `NormedAddCommGroup`, `IsUltrametricDist`, and `NormedSpace K X` typeclasses (noting that any normed field acting on a nontrivial ultrametric normed space is automatically ultrametric). The paper's condition $\|x\| \in \mathbb{K}$ for the real norm $\|x\| \in \mathbb{R}$ is formalized canonically via membership in the range of `algebraMap F ℝ` for a common subfield $F$ equipped with `[Field F] [Algebra F ℝ] [Algebra F K]`, uniquely transporting $\|x\|$ to `normScalar F x : K` independently of the choice of subfield $F$. This simultaneously covers valued subfields of $\mathbb{R}$ (`F = K` under `[Algebra K ℝ]`), $p$-adic fields (`F = ℚ` on $\mathbb{Q}_p$, where every $p$-adic norm is rational), and extensions of $\mathbb{R}$ (`F = ℝ` under `[Algebra ℝ K]`), alongside arbitrary-scalar ultrametric inequalities valid in arbitrary characteristic.
- **Concrete Bridges, Sharpness, and Infinite-Dimensional $p$-Adic Witnesses**: Connects the Section 2 non-Archimedean Clarkson angle over $\mathbb{K} = \mathbb{R}$ back to the classical Section 1 Clarkson angle, instantiates the `[Algebra K ℝ]` subfield theorems on $\mathbb{Q}$ equipped with the $2$-adic absolute value (`WithAbs (Rat.AbsoluteValue.padic 2)`), exhibits a weighted $2$-adic normed plane $\mathbb{Q}_2 \times \mathbb{Q}_2$ where the two asymmetric bounds inside $\min$ in Theorem 2.1 are strictly distinct ($1/4 < 3/8$) and the minimum is attained with equality on vectors of unequal norm, and proves unconditional specializations and linearly independent witnesses on both finite-dimensional spaces $\iota \to \mathbb{Q}_p$ and infinite-dimensional bounded sequence spaces $\ell^\infty(\mathbb{N}, \mathbb{Q}_p)$.
- **Section 3 (Conclusions)**: Narrative summary of Sections 1 and 2; all mathematical claims are covered by the modules below.

## Section-to-Module Mapping

| Paper section | Module | Key declarations (`Papers.arxiv_2606_01740`) |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2606_01740.lean` | Re-exports all submodules below |
| Section 1: Introduction (lines 91–126) | `Papers/arxiv_2606_01740/Archimedean.lean` | `clarksonAngle`, `clarksonAngle_le_massera_schaffer`, `clarksonAngle_le_maligranda`, `massera_schaffer_maligranda`, `massera_schaffer_le_dunkl_williams`, `clarksonAngle_le_dunkl_williams`, `massera_schaffer_maligranda_pecaric_rajic`, `massera_schaffer_maligranda_pecaric_rajic_Icc`, `exists_strict_chain_euclidean_fin_two`, `exists_pecaric_rajic_three_witness_lp_real_two` |
| Section 2: Non-Archimedean Inequalities (lines 131–212) | `Papers/arxiv_2606_01740/Nonarchimedean.lean` | `isUltrametricDist_of_normedSpace_ne_zero`, `norm_inv_smul_sub_le_min`, `norm_sum_inv_smul_le_inf`, `normScalar`, `nonarchClarksonAngle`, `nonarchClarksonAngle_le_left`, `nonarchClarksonAngle_le_right`, `nonarch_massera_schaffer`, `nonarch_massera_schaffer_subfield`, `nonarch_massera_schaffer_maligranda_pecaric_rajic`, `nonarch_massera_schaffer_maligranda_pecaric_rajic_Icc`, `nonarch_massera_schaffer_maligranda_pecaric_rajic_subfield`, `nonarch_massera_schaffer_of_pecaric_rajic`, `nonarch_massera_schaffer_padic_pi`, `nonarch_pecaric_rajic_padic_pi` |
| Bridges, $2$-adic sharpness & $\ell^\infty(\mathbb{N}, \mathbb{Q}_p)$ witnesses | `Papers/arxiv_2606_01740/PadicSpaces.lean` | `nonarchClarksonAngle_real`, `nonarch_massera_schaffer_withAbs_padic_pi`, `exists_withAbs_padic_subfield_witness`, `WeightedPadicPlane`, `WeightedPadicPlane.strict_branch_separation_and_min_attainment`, `nonarch_massera_schaffer_lp_top_padic`, `nonarch_pecaric_rajic_lp_top_padic`, `not_finiteDimensional_lp_top_padic`, `exists_infinite_dim_padic_pecaric_rajic_witness` |
