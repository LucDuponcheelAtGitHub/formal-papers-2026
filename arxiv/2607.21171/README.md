# Formalization of `arXiv:2607.21171`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ayon Roy and Anupam Singh, *Surjectivity of Engel Maps over trace zero
matrices in $\mathrm{M}_2(\mathcal{O})$* (`arXiv:2607.21171`).

## Source & Attribution

- **Title**: *Surjectivity of Engel Maps over trace zero matrices in $\mathrm{M}_2(\mathcal{O})$*
- **Author(s)**: Ayon Roy, Anupam Singh
- **Copyright**: Copyright © 2026 Ayon Roy, Anupam Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.21171 (`arXiv:2607.21171v2`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, intermediate propositions and lemmas, both main lifting theorems
(`theorem_th1` and `theorem_th2`), and Corollary 4.7 (`corollary_largeenough`) are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no
external axioms.

In particular, `Papers/arxiv_2607_21171/FieldSurjectivity.lean` gives a self-contained proof of
`surjective_slEngelMap_field`, showing that for **every** field $k$ of characteristic $\neq 2$ and
every $m \in \mathbb{N}$, the $(m+1)$-th Engel map $\bar e_{m+1} \colon \mathfrak{sl}_2(k)^2 \to
\mathfrak{sl}_2(k)$ is unconditionally surjective (via an explicit orthogonal involution
$h_2 \in \mathfrak{sl}_2(k)$ with $h_2^2 = I$ and $\mathrm{tr}(g h_2) = 0$). Consequently,
Corollary 4.7 (`corollary_largeenough`) holds without any cardinality lower bound on the residue
field $k$.

See [Formalization Notes](#formalization-notes) for a note on an intermediate proof-step discrepancy in Section 2 (the
codomain of the derivative map $De_{m+1}^{\mathcal{O}_{j+1}}$) together with a compiling
$\mathbb{Z}/9\mathbb{Z}$ witness and its repair on $\mathfrak{sl}_2^\circ(\mathcal{O}_{j+1})$.

## Module Map

- [Papers/arxiv_2607_21171.lean](Papers/arxiv_2607_21171/): umbrella module importing all submodules.
- [Defs.lean](Papers/arxiv_2607_21171/Defs.lean): Engel word maps `engelMap` and `slEngelMap`, derivative map `engelDeriv`
  and `slEngelDerivLin`, first-order Taylor expansion (`engelMap_add_sq_zero`), scalar annihilation
  (`engelDeriv_scalar`), `IsRegularSemisimple`, `IsCyclicMatrix` (via `Module.End.IsCyclicEnd`),
  and the quotient tower `levelRing` / `levelProj` / `levelToResidue` (with centralizers,
  orthogonal complements, and the trace bilinear form on $\mathfrak{sl}_2(k)$ represented
  canonically via Mathlib `Subalgebra.centralizer`, `LinearMap.BilinForm.orthogonal`, and
  `LieAlgebra.SpecialLinear.traceBilinFormSl`).
- [Fibers.lean](Papers/arxiv_2607_21171/Fibers.lean): algebraic-closure characterization of regular semisimplicity
  (`isRegularSemisimpleField_iff_nodup_roots_algebraicClosure`,
  `isRegularSemisimple_iff_nodup_roots_algebraicClosure`), nilpotent fiber construction
  (`prop_nilpotent_engel`, `remark_nilpotent_engel_sl`), centralizer intersection (`lemma_fiber_one`),
  orthogonality (`lemma_fiber_ortho`), Jordan canonical conjugacy for cyclic non-regular-semisimple
  matrices, and `prop_h2_regular_semisimple` (`lem h2 regular semisimp`).
- [Lifting.lean](Papers/arxiv_2607_21171/Lifting.lean): completeness lifting across all quotient levels
  (`lifting_complete_level`, `lifting_complete_level_of_step`), surjectivity of $De_{m+1}$ over
  fields and local rings via Nakayama's lemma (`surjective_slEngelDerivLin_field`,
  `surjective_slEngelDerivLin_levelRing`), length-2 lifting (`lemma_adelic_two`), full complete
  local PIR lifting (`prop_adelic_two`), and the `ZMod 9` derivative-codomain erratum witness.
- [FieldSurjectivity.lean](Papers/arxiv_2607_21171/FieldSurjectivity.lean): unconditional surjectivity of $\bar e_{m+1}$ on
  $\mathfrak{sl}_2(k)$ (`surjective_slEngelMap_field`, `range_engelMap_field_eq_sl`) and on the
  Lie bracket (`surjective_sl_lieBracket_field`) for any field $k$ of characteristic $\neq 2$.
- [Surjectivity.lean](Papers/arxiv_2607_21171/Surjectivity.lean): `prop_cyclic_nilpotent_central`,
  `prop_regular_semisimple_central`, `prop_lifting_central_result_1`,
  `lemma_splitting_scalar_and_trace_zero`, `lemma_lift_of_zero`, `theorem_th1`,
  `lemma_from_m2_to_trace_zero`, `theorem_th2`, and `corollary_largeenough_of_field_surj`.
- [Applications.lean](Papers/arxiv_2607_21171/Applications.lean): unconditional `theorem_th1_unconditional` and
  `corollary_largeenough`, nilpotent-maximal-ideal completeness
  (`isAdicComplete_of_maximalIdeal_pow_eq_bot`), and concrete intended-domain instantiations and
  matrix witnesses over $\mathbb{Z}/9\mathbb{Z}$ and $\mathbb{Q}\llbracket X \rrbracket$.

## Source-to-Lean Correspondence

| Compiled source item (`arXiv:2607.21171`) | Lean declaration(s) |
| :--- | :--- |
| Section 1, Problems ,  (`intro.tex`) | `theorem_th1`, `theorem_th2` |
| Section 2, Definitions (regular semisimple, cyclic, `Lie-Engel-maps.tex`) | `IsRegularSemisimple`, `IsCyclicMatrix` |
| Section 2, Lemma  (`Lie-Engel-maps.tex`) | `lifting_complete_level`, `lifting_complete_level_of_step` |
| Section 2, Remark  (`Lie-Engel-maps.tex`) | `engelDeriv_scalar` |
| Section 2, Lemma  (`Lie-Engel-maps.tex`) | `lemma_adelic_two`, `lemma_adelic_of_maximalIdeal_sq_eq_bot` |
| Section 2, Proposition  (`Lie-Engel-maps.tex`) | `prop_adelic_two` |
| Section 3, Proposition  & Remark (`fibers.tex`) | `prop_nilpotent_engel`, `remark_nilpotent_engel_sl` |
| Section 3, Lemmas ,  (`fibers.tex`) | `lemma_fiber_one`, `lemma_fiber_ortho` |
| Section 3, Propositions ,  (`fibers.tex`) | `prop_cyclic_nilpotent_central`, `prop_regular_semisimple_central` |
| Section 3, Proposition  & Remark  (`fibers.tex`) | `prop_h2_regular_semisimple`, `remark_regular_semi_criterion_sl` |
| Section 4, Proposition  (`surj.tex`) | `prop_lifting_central_result_1` |
| Section 4, Lemmas ,  (`surj.tex`) | `lemma_splitting_scalar_and_trace_zero`, `lemma_lift_of_zero` |
| Section 4, Theorem  (`surj.tex`) | `theorem_th1`, `theorem_th1_iff_forall`, `theorem_th1_unconditional` |
| Section 4, Lemma  (`surj.tex`) | `lemma_from_m2_to_trace_zero` |
| Section 4, Theorem  (`surj.tex`) | `theorem_th2` |
| Section 4, Corollary  (`surj.tex`) | `corollary_largeenough`, `corollary_largeenough_of_field_surj` |

## Formalization Notes

### 1. Codomain of the Derivative Map $De_{m+1}^{\mathcal{O}_{j+1}}$

- **Source location**: `Lie-Engel-maps.tex` (`arXiv:2607.21171`),
  Section 2, lines 37, 49, 53, 82, 126–135 (proof of Lemma 2.5, ), and
  lines 145, 199–208, 223 (proof of Proposition 2.6, ); and
  `surj.tex`, Section 4, line 88 (Step II in the proof of
  Theorem 4.6, ).
- **Discrepancy**: In Section 2 (and Step II of Theorem 4.6 in Section 4), the source defines
  $\mathfrak{sl}_2(\mathcal{O}_{j+1}) = \{P \in \mathrm{M}_2(\mathcal{O}_{j+1}) \mid
  \mathrm{tr}(P) \in \mathfrak{m}_{j+1}\}$, writes
  $De_{m+1}^{\mathcal{O}_{j+1}} \colon \mathfrak{sl}_2(\mathcal{O}_{j+1}) \times
  \mathfrak{sl}_2(\mathcal{O}_{j+1}) \to \mathfrak{sl}_2(\mathcal{O}_{j+1})$, and asserts in the
  proofs of Lemma 2.5, Proposition 2.6, and Theorem 4.6 that
  $(\mathfrak{sl}_2(\mathcal{O}_{j+1}) / \mathrm{Im}(De_{m+1}^{\mathcal{O}_{j+1}}))
  \otimes_{\mathcal{O}_{j+1}} k \cong \mathrm{coker}(\overline{De}_{m+1}) = \{0\}$,
  concluding $\mathrm{Im}(De_{m+1}^{\mathcal{O}_{j+1}}) = \mathfrak{sl}_2(\mathcal{O}_{j+1})$
  by Nakayama's lemma.
  In fact, $De_{m+1}^{\mathcal{O}_{j+1}}(X, Y) = [De_m^{\mathcal{O}_{j+1}}(X, Y), g_2] -
  [Y, e_m^{\mathcal{O}_{j+1}}(g_1, g_2)]$ is a difference of commutators, so
  $\mathrm{tr}(De_{m+1}^{\mathcal{O}_{j+1}}(X, Y)) = 0$ identically (`trace_engelDeriv_succ` in
  `Papers/arxiv_2607_21171/Defs.lean`). Whenever $\mathfrak{m}_{j+1} \neq 0$, elements of
  $\mathfrak{sl}_2(\mathcal{O}_{j+1})$ with nonzero trace in $\mathfrak{m}_{j+1}$ cannot lie
  in $\mathrm{Im}(De_{m+1}^{\mathcal{O}_{j+1}})$ (and
  $\mathfrak{sl}_2(\mathcal{O}_2)/\mathfrak{m}_2\mathfrak{sl}_2(\mathcal{O}_2)$ has $k$-dimension
  $4$ rather than $3$, because the generator $\mathrm{diag}(0, \pi_2)$ does not lie in
  $\mathfrak{m}_2 \mathfrak{sl}_2(\mathcal{O}_2)$).
- **Compiling counterexample**: Over $\mathcal{O}_2 = \mathbb{Z}/9\mathbb{Z}$ (a local principal
  ideal ring of length $2$ with residue field $\mathbb{F}_3$ of characteristic $3 \neq 2$,
  satisfying all standing assumptions of the paper), `Lifting.lean` proves:
  - `erratum_zmod9_diag_mem_modMaximalSl2`:
    $\mathrm{diag}(3, 0) \in \mathfrak{sl}_2(\mathbb{Z}/9\mathbb{Z})$ (`modMaximalSl2 (ZMod 9)`).
  - `erratum_zmod9_deriv_ne_diag`: for every $m \in \mathbb{N}$ and all
    $g_1, g_2, X, Y \in \mathrm{M}_2(\mathbb{Z}/9\mathbb{Z})$,
    $De_{m+1}^{\mathbb{Z}/9\mathbb{Z}}(X, Y) \neq \mathrm{diag}(3, 0)$.
- **Repair**: Using $\mathrm{char}(k) \neq 2$, $2$ is a unit in $\mathcal{O}_{j+1}$. Since the
  remainder $\delta_j D_0 = A_{j+1} - e_{m+1}(g_1, g_2)$ satisfies
  $\delta_j \mathrm{tr}(D_0) = \mathrm{tr}(\delta_j D_0) = 0$, replacing $D_0$ by its trace-free
  part $D = D_0 - (2^{-1}\mathrm{tr}(D_0)) I \in \mathfrak{sl}_2^\circ(\mathcal{O}_{j+1})$
  preserves $\delta_j D = \delta_j D_0$ (`exists_sl_sub_eq_smul_levelRing` in `Lifting.lean`).
  Restricting $De_{m+1}^{\mathcal{O}_{j+1}}$ to the rank-$3$ free module
  $\mathfrak{sl}_2^\circ(\mathcal{O}_{j+1})$ (`slEngelDerivLin`), Nakayama's lemma genuinely
  yields $\mathrm{Im}(De_{m+1}^{\mathcal{O}_{j+1}}) = \mathfrak{sl}_2^\circ(\mathcal{O}_{j+1})$
  (`surjective_slEngelDerivLin_levelRing` in `Lifting.lean`), leaving all theorem statements of
  Lemma 2.5, Proposition 2.6, Theorem 4.4, and Theorem 4.6 true verbatim.
