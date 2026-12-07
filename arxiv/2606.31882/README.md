# Formalization of `arXiv:2606.31882v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title:** *Pointed Modal Abelian Logic, Algebraically*
**Authors:** Filip Jankovec and Wolfgang Poiger (2026)
**Source:** [arXiv:2606.31882v1](https://arxiv.org/abs/2606.31882v1) · *EPTCS* 447 (AiML 2026), pp. 518–531 · DOI: [`10.4204/EPTCS.447.29`](https://doi.org/10.4204/EPTCS.447.29)
**Umbrella module:** `Papers.arxiv_2606_31882` (`Papers/arxiv_2606_31882.lean`)

## Formalization Notes

Paper: Filip Jankovec and Wolfgang Poiger, *"Pointed Modal Abelian Logic, Algebraically"*,
[arXiv:2606.31882v1](https://arxiv.org/abs/2606.31882v1) (*EPTCS* 447, 2026, pp. 518–531,
DOI `10.4204/EPTCS.447.29`).

---

### 1. Axiom `(A5*)` in Remark 3.7 (Section 3.2)

#### Source Context

* **Section 3.2, Remark 3.7 following Lemma 3.6 (`l:modal basics`), `main.tex` lines 396–400:**
  > Let us also note that we could replace (A5) and (A6) with a single axiom
  > $$|\Box x| \land |\Box(x+x-p)-\Box x+\Box x -p| = 0 \qquad (\mathsf{A5}\ast)$$

#### Note

1. **Omitted parentheses in the printed equation:**
   In the literal expression $-\Box x + \Box x - p$, the terms $-\Box x$ and $+\Box x$ cancel,
   reducing the equation to $|\Box x| \land |\Box(x+x-p) - p| = 0$. This fails already on
   $\mathbb{R}_{-1}$ with the identity modality $\Box x = x$ at $x = 1$, where
   $|1| \land |3 - (-1)| = 1 \land 4 = 1 \ne 0$.
2. **Non-equivalence of the parenthesized form with `(A5)` and `(A6)`:**
   Restoring the intended parentheses gives
   $$|\Box x| \land |\Box(x+x-p) - (\Box x + \Box x - p)| = 0.$$
   This parenthesized identity indeed follows from `(A1)`–`(A6)` in every pointed modal Abelian
   $\ell$-group. However, over `(A1)`–`(A4)` it does not imply `(A6)` ($\Box(-p) = -\Box p$): on
   the strongly negatively pointed Abelian $\ell$-group $(\mathbb{Z}, -1)$ equipped with
   $\Box x := x \land 0$, axioms `(A1)`–`(A5)` and the parenthesized form of `(A5*)` all hold
   for every $x \in \mathbb{Z}$ (if $x \ge 0$ then $|\Box x| = 0$; if $x \le -1$ then
   $2x + 1 \le -1 < 0$ so $\Box(2x+1) = 2x+1 = \Box x + \Box x - (-1)$), whereas
   $\Box(-(-1)) = 1 \land 0 = 0 \ne 1 = -\Box(-1)$, so `(A6)` fails.

Nothing downstream in the paper depends on `(A5*)`, as all subsequent results use `(A5)` and
`(A6)` directly.

#### Lean Verification

Formalized in `Papers/arxiv_2606_31882/ModalAlgebras.lean` (inside `namespace Papers.arxiv_2606_31882`):

* `IsPointedModalAbelianLGroup.abs_box_inf_abs_box_sub_paren`: proves the parenthesized `(A5*)`
  identity from `(A1)`–`(A6)`.
* `not_A5_star_literal_real_id`: provides a counterexample to the literal printed formula on `ℝ_{-1}` with
  `box = id` at `x = 1`.
* `intInfZeroBox_isPointed_A1_to_A5_and_A5_star_paren_not_A6`: proves that `(ℤ, -1, x ↦ x ⊓ 0)`
  is a strongly negatively pointed Abelian $\ell$-group satisfying `(A1)`–`(A5)` and parenthesized
  `(A5*)` for all `x : ℤ` while violating `(A6)`.

---

### 2. Explicit Negativity Assumption in Lemma 3.6(viii) (`l:modal basics`)

#### Source Context

* **Section 3.2, Lemma 3.6 (`l:modal basics`), item (viii), `main.tex` lines 343–350 & 381–385:**
  The statement lists (viii) $p \le \Box p$ under "all pointed modal Abelian $\ell$-groups",
  while the proof explicitly invokes "$p \le 0$".

#### Formalization Note

Without $p \le 0$, the inequality $p \le \Box p$ does not hold in general: on $\mathbb{R}$ with
$p = 1 > 0$ (which is a pointed strong unit) and the constant zero modality $\Box x := 0$
(which satisfies `(A1)`–`(A6)`), one has $\Box p = 0 < 1 = p$. Making the intended standing
assumption `p ≤ 0` explicit yields `IsPointedModalAbelianLGroup.point_le_box_point` in
`Papers/arxiv_2606_31882/ModalAlgebras.lean`.

#### Lean Verification

Formalized in `Papers/arxiv_2606_31882/ModalAlgebras.lean` (inside `namespace Papers.arxiv_2606_31882`):

* `IsPointedModalAbelianLGroup.point_le_box_point`: proves `p ≤ box p` under the explicit
  hypothesis `hp : p ≤ 0`.
* `not_point_le_box_point_real_one_zero`: verifies that `(ℝ, 1, x ↦ 0)` satisfies
  `IsPointedModalAbelianLGroup` and `IsPointedStrongUnit (1 : ℝ)` while violating `(1 : ℝ) ≤ box 1`
  (since `box 1 = 0 < 1`).

## Source & Attribution

- **Title**: *Pointed Modal Abelian Logic, Algebraically*
- **Author(s)**: Filip Jankovec and Wolfgang Poiger
- **Source**: [https://arxiv.org/abs/2606.31882v1](https://arxiv.org/abs/2606.31882v1) (`arXiv:2606.31882v1`; published in *Proceedings of Advances in Modal Logic 2026 (AiML 2026)*, EPTCS 447, 2026, pp. 518–531, DOI [`10.4204/EPTCS.447.29`](https://doi.org/10.4204/EPTCS.447.29))
- **Copyright**: Copyright © 2026 Filip Jankovec and Wolfgang Poiger (retained by the original authors under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2606_31882.lean` and `Papers/arxiv_2606_31882/*.lean`) and accompanying `README.md` are an AI-generated formalization adapted from the source paper: informal definitions, lemmas, propositions, and theorems were translated into Lean 4 declarations with machine-checked proofs (with statement discrepancies documented in `## Formalization Notes`). Original source `.tex` files are not redistributed here. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Overview & Scope

This directory contains a `sorry`-free Lean 4 formalization (with all declarations scoped inside
`namespace Papers.arxiv_2606_31882`) of all definitions, lemmas, propositions, theorems, and
corollaries in Sections 1–4 of `arXiv:2606.31882v1`, together with the interval invariance claim
(`[p, 0]` closed under `□`) noted in Section 5, verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Section 5 otherwise outlines open questions for
future research.

Two statement-level discrepancies identified during formalization (the omitted parentheses and
non-equivalence in Remark 3.7 `(A5*)`, and the explicit `p ≤ 0` hypothesis in Lemma 3.6(viii)) are
documented with machine-checked counterexamples in
`## Formalization Notes`.

## Build

```bash
lake build
```

## Module Layout

| File | Scope |
|:--- |:--- |
| `Papers/arxiv_2606_31882/Defs.lean` | Strong units (`IsPointedStrongUnit`, `IsNegStrongUnit`), infinitesimals (`IsInfinitesimal`), radicals (`radical`), `PointedLatticeAddMonoidHom`, `latticeIdealClosure`, `IsModalAbelianLGroup`, `IsPointedModalAbelianLGroup` (with `id`, `0`, and $p=0$ instances), `PointedModalFormula`, `KripkeFrame`, `BoundedKripkeModel`, `KripkeValid`, `VarietyValid`, `InfinitaryDerivable`, `ComplexAlgebra`, and `canonicalRel`. |
| `Papers/arxiv_2606_31882/AbelianLGroup.lean` | Section 2: equivalences between `(SU)`, `(SU-)`, and standard strong order units, fundamental Abelian $\ell$-group identities, $\ell$-ideal join characterizations, infinitesimal radical theorem (`mem_radical_iff_isInfinitesimal`), and maximal $\ell$-ideal correspondence with `ℝ_{-1}` characters (`isMaximalLatticeIdeal_iff_exists_pointedHom_real`, `PointedLatticeAddMonoidHom.nonempty_real`). |
| `Papers/arxiv_2606_31882/ModalAlgebras.lean` | Section 3: Kripke soundness identities for `□`, basic laws in modal and pointed modal Abelian $\ell$-groups (plus the non-negative counterexample `not_point_le_box_point_real_one_zero`), `(A1*)` superadditivity equivalence, `(A5*)` counterexamples, complex algebra structure on `bℝ_{-1}^W`, algebraic soundness (`soundness_full_variety`), and bounded canonical models (`canonicalFrame`, `canonicalModel`). |
| `Papers/arxiv_2606_31882/TruthLemma.lean` | Section 4.1: homomorphism dichotomy (`dichotomy_pointedHom_real`), dyadic density (`exists_dyadic_btwn`) and separating terms (`sepTerm`), four-way characterization of canonical accessibility (`canonicalRel_tfae`), negative-cone kernel closure (`box_eq_zero_of_mem_latticeIdealClosure`), and the Truth Lemma (`pointedHom_box_eq_sInf`, `truth_lemma`). |
| `Papers/arxiv_2606_31882/Completeness.lean` | Section 4.2 & Section 5 remark: bounded-truncation stabilization, strongly negatively pointed principal $\ell$-ideal subalgebra (`principalBox`, `principalPoint`), infinitary algebraic completeness (`completeness`), and `[p, 0]` invariance under `□` (`IsPointedModalAbelianLGroup.box_mem_Icc_point_zero`). |
| `Papers/arxiv_2606_31882.lean` | Umbrella module re-exporting all five submodules. |
| `## Formalization Notes` | Statement discrepancies and formalization notes for Remark 3.7 `(A5*)` and Lemma 3.6(viii). |

## Paper-to-Lean Correspondence

All declarations below reside in `namespace Papers.arxiv_2606_31882`:

| Paper item (`arXiv:2606.31882v1`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Definition 2.1 (`def:AbelianLGroup`) | `[AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]` | Built on Mathlib's ordered lattice-group hierarchy. |
| Definition 2.2 (`def:StrongUnit`, `(SU)`, `(SU-)`, $\mathbf{R}_{-1}$) | `IsPointedStrongUnit`, `IsNegStrongUnit`, `isPointedStrongUnit_iff_isNegStrongUnit_of_nonpos`, `isPointedStrongUnit_iff_isStrongOrderUnit_neg`, `isPointedStrongUnit_neg_one_real` | Connects pointed strong units to `Order.IsStrongOrderUnit (-p)` when `p ≤ 0`. |
| Lemma 2.4 (`l:identities`, (i)–(v)) | `eq_inf_zero_add_sup_zero`, `sup_sub_zero_inf_sup_sub_zero`, `sup_add_right_eq_sup`, `sub_inf_eq_sub_sup_zero`, `abs_add_le_abs_add_abs` | All five identities proved unconditionally for Abelian $\ell$-groups. |
| Ideal closure $C(S)$ & join (`(IG)`, `(IG*)`) | `latticeIdealClosure`, `latticeIdealClosure_eq_sInf`, `mem_latticeIdealClosure_union_iff`, `mem_latticeIdealClosure_insert_principal_iff`, `exists_abs_le_add_nsmul_of_notMem` | Realizes $C(S)$ via finite lists of generators and derives the maximal-ideal join bound. |
| Infinitesimals & radical (`(INF)`, `(INF-)`, Lemma 2.6 `l:infinitesimal`) | `IsInfinitesimal`, `radical`, `isInfinitesimal_iff_neg`, `isInfinitesimal_iff_two_pow_neg`, `mem_radical_iff_isInfinitesimal` | Proves `a ∈ radical A ↔ IsInfinitesimal p a` for any strong unit `p`. |
| Lemma 2.7 (`l:max ideal correspondence`) | `PointedLatticeAddMonoidHom`, `PointedLatticeAddMonoidHom.isMaximalLatticeIdeal_ker`, `isMaximalLatticeIdeal_iff_exists_pointedHom_real`, `PointedLatticeAddMonoidHom.nonempty_real` | Bijection between maximal $\ell$-ideals and pointed homomorphisms into `ℝ_{-1}` (and nonemptiness when `p ≠ 0`). |
| Language $\mathfrak{L}_p$, Definition 3.1 (`definition:Model`), Definition 3.2 | `PointedModalFormula`, `KripkeFrame`, `BoundedKripkeModel`, `BoundedKripkeModel.eval`, `BoundedKripkeModel.bounded_eval`, `BoundedKripkeModel.Satisfies`, `KripkeValid` | Infimum over empty successor set defaults to `0` (`Real.sInf_empty`). |
| Lemma 3.3 (`lemma:Soundness`, (i)–(vi)) | `BoundedKripkeModel.eval_box_sub_le`, `eval_box_add_self`, `eval_box_sup_zero`, `eval_box_inf`, `eval_abs_box_point_sub_inf_abs_box`, `eval_neg_box_point` | Proved directly from boundedness of `BoundedKripkeModel.eval`. |
| Definition 3.4 (`definition:ModalAbelienellGroup`), Example 3.5 | `IsModalAbelianLGroup`, `IsPointedModalAbelianLGroup`, `VarietyValid`, `instIsPointedModalAbelianLGroupId`, `instIsPointedModalAbelianLGroupZero`, `instIsPointedModalAbelianLGroupOfZero` | Covers `(A1)`–`(A6)`, `□₁ = id`, `□₂ = 0`, and conservative `p = 0` expansion. |
| Lemma 3.6 (`l:modal basics`, (i)–(ix)) | `IsModalAbelianLGroup.box_zero`, `box_two_pow_nsmul`, `box_nonneg`, `box_mono`, `IsPointedModalAbelianLGroup.box_add_point`, `box_sub_point`, `box_add_zsmul_point`, `box_sup_point`, `point_le_box_point`, `not_point_le_box_point_real_one_zero`, `box_neg_nsmul_point` | Item (viii) (`point_le_box_point`) explicitly records `p ≤ 0` as required by the proof, with counterexample `not_point_le_box_point_real_one_zero`. |
| Remark 3.7 `(A1*)` & `(A5*)` | `isModalAbelianLGroup_iff_add_le`, `isModalAbelianLGroup_iff_superadd`, `IsPointedModalAbelianLGroup.abs_box_inf_abs_box_sub_paren`, `not_A5_star_literal_real_id`, `intInfZeroBox_isPointed_A1_to_A5_and_A5_star_paren_not_A6` | Proves `(A1) ↔ (A1*)`, proves parenthesized `(A5*)` from `(A1)`–`(A6)`, and records counterexamples (see `## Formalization Notes`). |
| Definition 3.8 (`definition:ComplexAlgebra`), Proposition 3.9 (`proposition:SoundnessFullVariety`) | `ComplexAlgebra`, `complexPoint`, `complexBox`, `instIsPointedModalAbelianLGroupComplexBox`, `instIsPointedModalAbelianLGroupComplexBoxMk`, `isPointedStrongUnit_complexPoint`, `BoundedKripkeModel.eval_eq_coe_evalAlg_complexAlgebra`, `soundness_full_variety` | Complex algebras on `bℝ_{-1}^W` and algebraic soundness `VarietyValid φ → KripkeValid φ`. |
| Definition 3.10 (`definition:CanonicalFrames`) | `canonicalRel`, `PointedLatticeAddMonoidHom.nonempty_real`, `canonicalFrame`, `canonicalModel` | Nonemptiness of `Hom(A_p, ℝ_{-1})` proved for `p ≤ 0`, `IsPointedStrongUnit p`, `p ≠ 0`. |
| Lemma 4.1 (`l:dichotomy u`) | `dichotomy_pointedHom_real` | Either `∀ a, u (box a) = 0` or `u (box p) = -1`. |
| Lemma 4.2 (`l:term separator`, (i)–(iii)) | `exists_dyadic_btwn`, `sepTerm`, `sepTerm_nonpos`, `sepTerm_real_eq_zero_iff`, `map_sepTerm_box_eq` | Dyadic density in `ℝ` and separating terms $t_d(x) = (2^k \cdot x + z \cdot p) \land 0$. |
| Lemma 4.3 (`l:uRv`, (1)–(4)) | `canonicalRel_tfae` | Four-way equivalence for `canonicalRel box p u v`. |
| Lemma 4.4 (`l:almost ideal`) | `box_eq_zero_of_mem_latticeIdealClosure` | Nonpositive elements of `C({x ≤ 0 | u (box x) = 0})` satisfy `u (box a) = 0`. |
| Theorem 4.5 (`theorem:TruthLemmaBox`), Corollary 4.6 (`Lemma:TruthLemma`) | `pointedHom_box_eq_sInf`, `truth_lemma` | Modal clause and full inductive Truth Lemma for strongly negatively pointed algebras. |
| Rule `(BV)` (`r:BE*`), Definition 4.7 (`definition:InfinitaryDerivability`) | `PointedModalFormula.truncVar`, `PointedModalFormula.substTrunc`, `InfinitaryDerivable`, `varietyValid_substTrunc_of_varietyValid`, `BoundedKripkeModel.exists_nat_eval_substTrunc_eq` | Truncation substitution $\varphi^k$ and infinitary algebraic derivability $\vdash_\infty \varphi$. |
| Lemma 4.8 (`l:soubgroup with strong unit`) | `box_mem_principalLatticeIdeal`, `principalBox`, `principalPoint`, `instIsPointedModalAbelianLGroupPrincipalBox`, `isPointedStrongUnit_principalPoint` | Principal $\ell$-ideal generated by `p` forms a strongly negatively pointed subalgebra. |
| Theorem 4.9 (`t:completeness`) | `completeness` | `KripkeValid φ ↔ InfinitaryDerivable φ` ($\vDash \varphi \iff \vdash_\infty \varphi$). |
| Section 5 remark (`[p, 0]` invariance) | `IsPointedModalAbelianLGroup.box_mem_Icc_point_zero` | Shows `Set.Icc p 0` is closed under `box` when `p ≤ 0`. |
