# Splitting of Operations for Hom-Diassociative Algebras and Hom-Triassociative Algebras

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled preprint `Homquadri_six_dendriformVersion2.tex` (`arXiv:2601.00040v2`), where the Introduction is Section 1 and the mathematical body comprises Sections 2–5. Each item records a discrepancy between the printed statement or table and the formalized mathematics, together with the corresponding compiling Lean counterexample and amended statement in `Papers.arxiv_2601_00040`.

### Section 2 (`HomDendriform.lean`)

1. **Definition 2.6 (lines 213–223) — Missing twist-commutation hypothesis on averaging operators**:
   The printed definition of an averaging operator `H` on a Hom-associative algebra `(A, μ, α)` states only the two bilinear identities `H(x) ⋆ H(y) = H(H(x) ⋆ y) = H(x ⋆ H(y))` and omits `H ∘ α = α ∘ H`. Without `H ∘ α = α ∘ H`, the induced operations `x ⊣ y = x ⋆ H(y)` and `x ⊢ y = H(x) ⋆ y` can fail the Hom-diassociative axioms (for instance `(x ⊣ y) ⊣ α(z) = α(x) ⊣ (y ⊣ z)`).
   - **Counterexample**: `averaging_without_comm_fails_dashv_dashv` constructs a multiplicative Hom-associative algebra on `ℚ × ℚ` and a linear map `H` satisfying both averaging identities everywhere, while failing `(x ⊣ y) ⊣ α(z) = α(x) ⊣ (y ⊣ z)`.
   - **Formalized statement**: `HomAssociative.IsAveragingOp` includes `comm_twist : ∀ x, H (A.twist x) = A.twist (H x)`, under which `HomAssociative.toHomDiassociative` holds.

2. **Example 2.9 (lines 253–288) — Missing parameter constraint on Rota–Baxter matrices**:
   For the 3-dimensional Hom-diassociative algebra `example1_9 a`, the three matrices `R₁(r₃₂, r₃₃)`, `R₂(r₃₂)`, and `R₃(r₃₂, r₃₃)` satisfy the two bilinear weight-`0` Rota–Baxter identities unconditionally (`example1_9R1_rb`, `example1_9R2_rb`, `example1_9R3_rb`), but commute with the twist map `α` if and only if `(a - 1) * r₃₂ = 0`.
   - **Counterexample**: `example1_9_not_isRotaBaxterZero_of_ne` proves that whenever `a ≠ 1` and `r₃₂ ≠ 0`, none of `R₁`, `R₂`, `R₃` is a weight-`0` Rota–Baxter operator (`HomDiassociative.IsRotaBaxterZero`).
   - **Amended characterizations**: `example1_9R1_isRotaBaxterZero_iff`, `example1_9R2_isRotaBaxterZero_iff`, and `example1_9R3_isRotaBaxterZero_iff`.

### Section 3 (`HomQuadriDendriform.lean`)

3. **Example 3.5 (lines 377–391) — Missing twist-invariance and twist-surjectivity hypotheses for the difference ideal**:
   The text asserts that the submodule `I_D` spanned by `x ≺_⊣ y - x ≺_⊢ y` and `x ≻_⊣ y - x ≻_⊢ y` (`diffIdeal`) is an ideal of `D` and yields a quotient Hom-dendriform algebra `D / I_D`. In general, `I_D` need not be `α`-invariant (even when `α` is bijective), and even when `D` is multiplicative and `α(I_D) ⊆ I_D`, `I_D` need not absorb multiplication unless `α` is surjective.
   - **Counterexamples**: `diffIdeal_not_twist_invariant_ex` (bijective `α` on `ℚ²` where `e₂ ∈ diffIdeal` yet `α(e₂) ∉ diffIdeal`) and `diffIdeal_not_ideal_of_nonSurj_ex` (multiplicative algebra on `ℚ × ℚ` with `α = 0` where `diffIdeal` is `α`-invariant yet not closed under `≺_⊢`).
   - **Amended results**: `HomQuadriDendriform.isIdeal_diffIdeal` and `HomQuadriDendriform.quotDendriform` assume `htwist : ∀ z ∈ A.diffIdeal, A.twist z ∈ A.diffIdeal` and `hsurj : Function.Surjective A.twist`.

4. **Proposition 3.6 (lines 396–399) — Typographical duplication in componentwise product formula**:
   The display on lines 396–399 prints `(a₁, b₁) ≺_⊢ (a₂, b₂) = (a₁ ≺_⊢ a₂, b₂ ≺_⊢ b₂)` (and similarly for `≺_⊣`, `≻_⊢`, `≻_⊣`), whereas the proof on lines 416–419 uses `(a₁ ≺ a₂, b₁ ≺ b₂)`. The formalization (`HomQuadriDendriform.prod`) implements the intended componentwise product.

5. **Theorem 3.13 (lines 537–578) — Missing twist-surjectivity hypothesis in the quotient representation**:
   The proof defines `(x + I_D) ≺_l y = x ≺_⊢ y`, which is only well-defined on `D / I_D` when `(x ≺_⊣ y - x ≺_⊢ y) ≺_⊢ z = 0` for all `z` of the form `α(u)`. Without surjectivity of `α`, the quotient action is not well-defined even for multiplicative `D` with an ideal `I_D`.
   - **Counterexample**: `quotRep_not_wellDefined_of_nonSurj` constructs a multiplicative algebra on `ℚ` with `α = 0` where `diffIdeal = ⊤` is an ideal, `1 ∈ diffIdeal`, yet `1 ≺_⊢ 1 ≠ 0`.
   - **Amended construction**: `HomQuadriDendriform.quotRep`, `HomQuadriDendriform.isRelativeAveragingOp_quotMkQ`, and `HomQuadriDendriform.quotRep_toHomQuadriDendriform_eq` under `htwist` and `hsurj`.

### Section 4 (`HomSixDendriform.lean`, `HomTriassociative.lean`)

6. **Definition 4.4 (line 667) — Incorrect operation symbol in axiom `(sq15)`**:
   Line 667 prints `α(x) ≻_⊣ (y ≺_⊥ z) = α(x) ≺_⊣ (y ≺_⊢ z) = α(x) ≺_⊣ (y ≺_⊣ z)` with `≺_⊣` instead of `≻_⊣` on the middle and right terms. With the as-printed identity, standard dendriform algebras fail to embed into Hom-six-dendriform algebras, and Proposition 4.7 fails.
   - **Counterexamples**: `asPrinted_sq15_fails_on_dendriform` (`HomSixDendriform.lean`) and `asPrinted_sq15_fails_homTriassoc` (`HomTriassociative.lean`).
   - **Amended definition**: `HomSixDendriform` uses `α(x) ≻_⊣ (y ≺_⊥ z) = α(x) ≻_⊣ (y ≺_⊢ z) = α(x) ≻_⊣ (y ≺_⊣ z)` in `sq15_left'` and `sq15_right'`.

7. **Theorem 4.10 (lines 815–844) — Insufficient quotient ideal generators and missing twist hypotheses**:
   Theorem 4.10 quotes the quadri-dendriform difference ideal `I_D` (generated only by `≺_⊣ - ≺_⊢` and `≻_⊣ - ≻_⊢`), which does not identify `≺_⊥` with `≺_⊢` or `≻_⊥` with `≻_⊢` in `D / I_D`, so the quotient map `D → D / I_D` need not be a homomorphic relative averaging operator. It also requires `htwist` and `hsurj` as in Section 3.
   - **Counterexample**: `thm3_10_unrepaired_ideal_fails` exhibits a multiplicative Hom-six-dendriform algebra with bijective `α` where the quadri-dendriform `diffIdeal` is `⊥`, while `mkQ (1 ≺_⊥ 1) ≠ mkQ (1 ≺_⊢ 1)`.
   - **Amended construction**: `HomSixDendriform.sixDiffIdeal` adds the generators `x ≺_⊥ y - x ≺_⊢ y` and `x ≻_⊥ y - x ≻_⊢ y`, yielding `HomSixDendriform.isIdeal_sixDiffIdeal`, `HomSixDendriform.isSixIdeal_sixDiffIdeal`, `HomSixDendriform.quotAction`, `HomSixDendriform.isHomomorphicRelativeAveragingOp_quotMkQ`, and `HomSixDendriform.quotAction_toHomSixDendriform_eq`.

### Section 5 (`Classification.lean`, `AveragingOperators.lean`)

8. **Theorem 5.1 (lines 850–925) — Non-algebraic families, parameter restrictions, duplication, and non-exhaustiveness in 2D**:
   - `D₃(b)` (lines 880–894) satisfies `(Hq1)` if and only if `b = 0` (`twoDimD3Raw_hq1_iff`), and line 884 prints `e₁ ≻_⊢ e₁ = e₁` twice.
   - `D₄(γ)` (lines 895–908) satisfies `(Hq5)` if and only if `γ = 0` (`twoDimD4Raw_hq5_iff`).
   - `D₅(η)` (lines 909–923) fails `(Hq1)` for every `η` (`twoDimD5Raw_not_hq1`).
   - The list is not exhaustive over `ℂ`: `twoDim_not_exhaustive` proves that `HomQuadriDendriform.zero ℂ (Fin 2 → ℂ)` is not isomorphic to any valid family in Theorem 5.1.

9. **Theorem 5.2 (lines 929–1195) — Non-algebraic families, parameter restrictions, typographical omissions, and non-exhaustiveness in 3D**:
   - `D₄` (lines 993–1015) lists parameters `σ, η` in its header that do not appear in its multiplication table (`threeDimD4`).
   - `D₆` (lines 1036–1055) fails `(Hq2)` (`threeDimD6Raw_not_hq2`).
   - `D₇(a)` (lines 1056–1075) satisfies `(Hq3)` if and only if `a = 0` over characteristic `0` (`threeDimD7Raw_hq3_iff`).
   - `D₈` (lines 1077–1096) fails `(Hq5)` (`threeDimD8Raw_not_hq5`).
   - `D₁₃(a, b, c)` (lines 1174–1193) omits `a` in its header, prints `e₂ ≻_⊢ e₁ = e₃` twice on lines 1178–1179, and prints `≺_⊢` twice on lines 1181–1184 (so `precDashv = 0` in `threeDimD13`).
   - The list is not exhaustive over `ℂ`: `threeDim_not_exhaustive` proves that `HomQuadriDendriform.zero ℂ (Fin 3 → ℂ)` is not isomorphic to any valid family in Theorem 5.2.

10. **Propositions 5.3 and 5.4 (lines 1198–1476) — Unstated parameter constraints, invalid averaging operators, and non-exhaustiveness in 3D**:
    - Several listed operator families commute with `α` and satisfy the bilinear averaging identities only under additional constraints on their entries and algebra parameters; exact `↔` characterizations are proved for every constrained 2D and 3D family (`twoDimD1Op1_isAveragingOp_iff`, `twoDimD1Op2_isAveragingOp_iff`, `twoDimD2Op1_isAveragingOp_iff`, `twoDimD2Op2_isAveragingOp_iff`, `threeDimD1Op2_isAveragingOp_iff`, `threeDimD1Op3_isAveragingOp_iff`, `threeDimD5Op2_isAveragingOp_iff`, `threeDimD5Op3_isAveragingOp_iff`, `threeDimD10Op1_isAveragingOp_iff`–`threeDimD10Op4_isAveragingOp_iff`, `threeDimD11Op2_isAveragingOp_iff`–`threeDimD11Op4_isAveragingOp_iff`, `threeDimD12Op2_isAveragingOp_iff`). In particular, `threeDimD1Op3 t₂₃` (`t₂₃ ≠ 0`), `threeDimD10Op3 t₃₃ t₂₃` (`t₃₃ ≠ 0`), and `threeDimD11Op3 t₂₂` (`(η - 1) * t₂₂ ≠ 0`) fail the bilinear averaging identities themselves.
    - For Proposition 5.3 (lines 1198–1251), once the parameter restrictions on `D₁` and `D₂` are imposed, the listed matrix forms exhaust all averaging operators on the four valid 2-dimensional algebras (`twoDimD1_isAveragingOp_iff`, `twoDimD2_isAveragingOp_iff`, `twoDimD3Zero_isAveragingOp_iff`, `twoDimD4Zero_isAveragingOp_iff`).
    - Proposition 5.4 (lines 1254–1476) is not exhaustive on valid 3-dimensional algebras from Theorem 5.2: for `D₂(a)` (lines 1276–1282), only scalar multiples `t₂₂ I` (`threeDimD2Op1`) are listed, whereas `threeDimD2_isAveragingOp_iff` proves that the averaging operators are `threeDimD2ExtraOp1 t₂₂ t₃₂` (`[[t₂₂, 0, 0], [0, t₂₂, 0], [0, t₃₂, t₂₂]]`) and `threeDimD2ExtraOp2 t₃₂ t₃₃` (`[[0, 0, 0], [0, 0, 0], [0, t₃₂, t₃₃]]`), witnessed by `threeDimD2_not_exhaustive`; for `D₉(a, b)` (lines 1388–1394), only scalar multiples `t₃₃ I` (`threeDimD9Op1`) are listed, omitting `threeDimD9ExtraOp t₃₃` (`[[0, 0, 0], [0, 0, 0], [0, 0, t₃₃]]`), witnessed by `threeDimD9ExtraOp_isAveragingOp` and `threeDimD9_not_exhaustive`.
    - Neither matrix listed for `D₁₃` in Proposition 5.4 satisfies the bilinear averaging identities in general; exact `↔` characterizations (`threeDimD13Op1_isAveragingOp_iff`, `threeDimD13Op2_isAveragingOp_iff`) and explicit counterexamples (`threeDimD13Op1_not_isAveragingOp`, `threeDimD13Op2_not_isAveragingOp`) are proved.
    - Proposition 5.4 also lists operator matrices under the non-algebraic tables `D₆`, `D₇(a)`, and `D₈`; their behavior on both the raw tables and the `a = 0` specialization `threeDimD7Zero` is characterized in `threeDimD6Op1_isRawAveragingOp`, `threeDimD6Op2_isRawAveragingOp_iff`, `threeDimD6Op3_isRawAveragingOp_iff`, `threeDimD7Op1_isRawAveragingOp`, `threeDimD7Op1_isAveragingOp`, `threeDimD7Op2_isRawAveragingOp_iff`, `threeDimD7Op2_isAveragingOp_iff`, `threeDimD7Op3_isRawAveragingOp_iff`, `threeDimD7Op3_isAveragingOp_iff`, `threeDimD8Op1_isRawAveragingOp_iff`, `threeDimD8Op1_not_isRawAveragingOp`, `threeDimD8Op2_isRawAveragingOp_iff`, and `threeDimD8Op2_not_isRawAveragingOp`.

## Source & Attribution

- **Title**: *Splitting of operations for Hom-diassociative Algebras and Hom-triassociative Algebras*
- **Author(s)**: Abdelkader Hamdouni, Imed Basdouri, Mariem Jendoubi, Ahmed Zahari Abdou
- **Copyright**: Copyright © 2026 Abdelkader Hamdouni, Imed Basdouri, Mariem Jendoubi, Ahmed Zahari Abdou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.00040 (`arXiv:2601.00040v2`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes Sections 2–5 of the preprint `Homquadri_six_dendriformVersion2.tex` (`arXiv:2601.00040v2`, submitted 2026-01-08) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions or `sorry`s.

The formalization covers all definitions, constructions, propositions, theorems, corollaries, examples, and low-dimensional multiplication and averaging-operator tables in the preprint. Several results in `arXiv:2601.00040v2` omit necessary hypotheses (such as twist commutation for averaging and Rota–Baxter operators, twist-invariance and twist surjectivity for quotient constructions, and the `⊥`-difference generators in Theorem 4.10), contain printed axiom or table discrepancies, or present non-exhaustive classification lists (omitting e.g. the zero algebra in Theorems 5.1–5.2 and non-scalar averaging operators on `D₂` and `D₉` in Proposition 5.4). In each case, the sharp amended statements and exact classifications (including full arbitrary-operator `↔` classifications on all valid 2D algebras in Proposition 5.3) are proved, unverified tables are analyzed faithfully via `RawHomQuadriDendriform`, and compiling Lean counterexamples are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Preprint Section | Content | Lean Module |
|:--- |:--- |:--- |
| Section 2 | Hom-dendriform algebras (Defs. 2.1–2.2, Ex. 2.3), representations (Def. 2.4), Hom-diassociative algebras (Def. 2.5), Hom-associative algebras and averaging operators (Def. 2.6), Rota–Baxter operators of weight `0` (Def. 2.7, Prop. 2.8, Ex. 2.9) | [`HomDendriform.lean`](Papers/arxiv_2601_00040/HomDendriform.lean) |
| Section 3 | Hom-quadri-dendriform algebras (Defs. 3.1–3.2), splitting of Hom-diassociative algebras (Prop. 3.3), subalgebras and ideals (Def. 3.4), difference ideal quotient (Ex. 3.5), graph theorem (Prop. 3.6), hemi-semidirect products (Prop. 3.7), relative averaging operators (Defs. 3.8–3.9, Thm. 3.10, Prop. 3.11, Cor. 3.12), quotient representation (Thm. 3.13) | [`HomQuadriDendriform.lean`](Papers/arxiv_2601_00040/HomQuadriDendriform.lean) |
| Section 4 (part 1) | Hom-dendriform actions and semidirect products (Def. 4.1, Prop. 4.2), homomorphic relative averaging operators (Def. 4.3), Hom-six-dendriform algebras, morphisms, equivalences, subalgebras, and ideals (Defs. 4.4–4.5) | [`HomSixDendriform.lean`](Papers/arxiv_2601_00040/HomSixDendriform.lean) |
| Section 4 (part 2) | Hom-triassociative algebras and splitting (Def. 4.6, Prop. 4.7), induced Hom-six-dendriform structures (Thm. 4.8, Cor. 4.9), quotient action and relative averaging theorem (Thm. 4.10) | [`HomTriassociative.lean`](Papers/arxiv_2601_00040/HomTriassociative.lean) |
| Section 5 (part 1) | Averaging operators on Hom-quadri-dendriform algebras, 2D and 3D families (Thms. 5.1–5.2) with raw-table characterizations and non-exhaustiveness proofs | [`Classification.lean`](Papers/arxiv_2601_00040/Classification.lean) |
| Section 5 (part 2) | 2D and 3D averaging-operator matrix families, full 2D classifications, exact entry characterizations, and 3D non-exhaustiveness proofs (Props. 5.3–5.4) | [`AveragingOperators.lean`](Papers/arxiv_2601_00040/AveragingOperators.lean) |

Root umbrella module: [`../arxiv_2601_00040.lean`](Papers/arxiv_2601_00040/).
