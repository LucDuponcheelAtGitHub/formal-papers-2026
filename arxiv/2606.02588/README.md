# Lean-GAP: A Dataset of Formalized Graduate Algebra Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the graduate algebra exercises, group presentations, answer tables, and
formalization counterexample claims in `arXiv:2606.02588`, proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Lean-GAP: A Dataset of Formalized Graduate Algebra Problems*
- **Author(s)**: Seewoo Lee, Byung-Hak Hwang, Hyojae Lim, Jihoon Hyun, Ilkyoo Choi, Yeachan Park, Jineon Baek, Hyukpyo Hong, Keewoo Lee, Jaeseong Heo, Hyungryul Baik, Chul-hee Lee, Kyu-Hwan Lee
- **Copyright**: Copyright © 2026 Seewoo Lee, Byung-Hak Hwang, Hyojae Lim, Jihoon Hyun, Ilkyoo Choi, Yeachan Park, Jineon Baek, Hyukpyo Hong, Keewoo Lee, Jaeseong Heo, Hyungryul Baik, Chul-hee Lee, Kyu-Hwan Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.02588 (`arXiv:2606.02588v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Overview

The source preprint (`arXiv:2606.02588`) introduces the **Lean-GAP** dataset and methodology for
autoformalizing and human-verifying graduate algebra exercises from Dummit and Foote's *Abstract
Algebra*. Alongside empirical autoformalization benchmarks (§4 and Appendices A.1–A.3, A.5) and
expository discussion of geometric exercises (§5.1.1), the paper presents ten concrete algebra
problems (most as `sorry`-stubbed Lean 4 statements or answer-slot problems in §§3.3, 5.1–5.2, and
Appendix A.4) together with two explicit counterexample observations in §5.2.

Every mathematical theorem, group presentation, explicit answer definition, and counterexample
claim appearing in `main.tex` is formally proved inside
`namespace Papers.arxiv_2606_02588` using canonical `Mathlib` carriers under standard Lean axioms.

## Module Structure

- `Papers/arxiv_2606_02588.lean`: Top-level re-export umbrella.
- `Papers/arxiv_2606_02588/Defs.lean`: Shared group presentations (`F₂₀`, `M`, `QD`) via
  `PresentedGroup`, explicit answer definitions (`df1111Ans`, `df2511Ans`, `df2511Groups`),
  named subgroups of `QD` (`qdG₀`–`qdH₃`), and universe-polymorphic `df3216Lagrange`.
- `Papers/arxiv_2606_02588/ElementaryAlgebra.lean`: Non-commutativity of `GL₂(𝔽₂)`, `DF_1_1_11`,
  `DF_1_1_15` (counterexample to the initial `foldr` version and proof of the corrected version),
  `DF_2_3_21` (`(3, 1)` counterexample, repaired binomial congruences, and exact multiplicative
  order `p ^ (n - 1)`), `DF_3_2_16` (Lagrange's theorem and Fermat's little theorem), and
  `DF_4_4_5` (`Aut(D₄) ≃* D₄` via conjugation of `D₄ ◁ D₈`).
- `Papers/arxiv_2606_02588/SubgroupLattices.lean`: Order-16 semidirect product models for `M` and
  `QD`, `DF_2_5_14_4` (`Subgroup M ≃o AddSubgroup (ZMod 2 × ZMod 8)`), `DF_2_5_11_1`,
  `DF_2_5_11_2`, and completeness of the 15-subgroup lattice in Figure 2.
- `Papers/arxiv_2606_02588/QuinticGalois.lean`: Proof of `DF_14_8_6` that
  `(X ^ 5 + 15 * X + 12 : ℚ[X]).Gal ≃* F₂₀`, combining Eisenstein irreducibility at `p = 3`,
  an explicit 20-dimensional `ℤ[a, b] / (f(a), g(a, b))` splitting factorization, the discriminant
  identity `δ² = 5 · 7200²`, and the classification of odd transitive subgroups of `S₅` of order
  at most `20`.
- `Papers/arxiv_2606_02588/DiscreteValuationRing.lean`: Proof of `DF_16_2_2'` (`dim_F (M^n / M^{n+1}) = 1`
  for any discrete valuation ring `R`), including compatibility with `R`-scalar multiplication
  (`IsScalarTower R F V`) and a concrete instantiation on `ℤ_(2)` at `n = 3`.

## Source-to-Lean Correspondence

| Paper Reference (`main.tex`) | Mathematical Statement | Lean Declaration (`Papers.arxiv_2606_02588`) |
| :--- | :--- | :--- |
| §3.3 (`main.tex:478-479`) | `GL₂(𝔽₂)` is non-abelian | `gl2_zmod2_not_commutative` |
| §5.1.2 (`main.tex:741-757`) | Additive orders of all elements in `ℤ / 12ℤ` (`DF_1_1_11`) | `df1111Ans`, `df_1_1_11`, `df_1_1_11_explicit` |
| §5.1.3 (`main.tex:766-782`) | `Gal(x⁵ + 15x + 12 / ℚ) ≃* F₂₀` (`DF_14_8_6`) | `F20Gen`, `F₂₀`, `card_F20`, `quintic_irreducible`, `df_14_8_6` |
| §5.2 (`main.tex:789-799`) | Initial `foldr` disproof and corrected list-inversion law (`DF_1_1_15`) | `df_1_1_15_buggy_rhs_eq_prod`, `df_1_1_15_buggy_counterexample`, `df_1_1_15` |
| §5.2 (`main.tex:801-813`) | `(3, 1)` counterexample, repaired congruences for `n ≥ 2`, and order `p ^ (n - 1)` (`DF_2_3_21`) | `df_2_3_21_buggy_counterexample`, `df_2_3_21_1`, `df_2_3_21_order` |
| App. A.4 (`main.tex:1072-1086`) | Lagrange's theorem and Fermat's little theorem (`DF_3_2_16`, `DF_3_2_16'`) | `df3216Lagrange`, `lagrange_theorem`, `df_3_2_16_of_lagrange`, `df_3_2_16` |
| App. A.4 (`main.tex:1088-1095`) | `Aut(D₄) ≃* D₄` via `D₄ ◁ D₈` (`DF_4_4_5`) | `df_4_4_5` |
| App. A.4 (`main.tex:1099-1116`) | `Subgroup M ≃o AddSubgroup (ℤ/2ℤ × ℤ/8ℤ)` (`DF_2_5_14_4`) | `MGen`, `M`, `card_M`, `df_2_5_14_4` |
| App. A.4 & Fig. 2 (`main.tex:1118-1240`) | Subgroup lattice of `QD` and missing subgroups `A₀, …, A₅` (`DF_2_5_11_1`, `DF_2_5_11_2`) | `QDGen`, `QD`, `card_QD`, `df2511Ans`, `df2511Groups`, `df_2_5_11_1`, `df_2_5_11_2`, `df_2_5_11_complete_lattice` |
| App. A.4 (`main.tex:1251-1283`) | `dim_F (M^n / M^{n+1}) = 1` for a DVR `R` (`DF_16_2_2'`) | `dvr_ideal_pow_quot_finrank_canonical`, `df_16_2_2`, `df_16_2_2_nonvacuity_witness` |

## Formalization Notes

- **Verified counterexamples discussed in §5.2 (`main.tex:789-813`)**: The paper itself documents two
  faulty initial formalizations and their corrections:
  1. For Dummit–Foote Exercise 1.1.15 (`main.tex:792-799`), the initial formalization
     `(l.foldl (· * ·) 1)⁻¹ = (l.map (·⁻¹)).foldr (· * ·) 1` evaluates on the right-hand side to
     `a₁⁻¹ ⋯ aₙ⁻¹` (`df_1_1_15_buggy_rhs_eq_prod`) and fails for non-abelian groups, proved by
     `df_1_1_15_buggy_counterexample` on `[Equiv.swap 0 1, Equiv.swap 1 2]` in `Equiv.Perm (Fin 3)`.
     The corrected statement is proved in `df_1_1_15`.
  2. For Dummit–Foote Exercise 2.3.21 (`main.tex:803-813`), the initial formalization assuming only
     `0 < n` fails in Lean at the paper's counterexample `(p, n) = (3, 1)` because natural-number
     subtraction yields `1 - 2 = 0`, proved in `df_2_3_21_buggy_counterexample`. Strengthening to
     `2 ≤ n` restores both binomial congruences (`df_2_3_21_1`), while the multiplicative-order
     conclusion `orderOf (1 + p) = p ^ (n - 1)` in `(ZMod (p ^ n))ˣ` holds for all `1 ≤ n`
     (`df_2_3_21_order`).
- **Universe polymorphism of `df3216Lagrange` (`main.tex:1079-1085`)**: `df3216Lagrange.{u}` is
  quantified over arbitrary `G : Type u`, and `df_3_2_16_of_lagrange.{u}` genuinely applies the
  hypothesis `h : df3216Lagrange.{u}` to `ULift.{u} (ZMod p)ˣ`.
- **Canonical `F`-vector space structure in `DF_16_2_2'` (`main.tex:1276-1282`)**: Beyond the
  existential statement `∃ _ : Module F V, Module.finrank F V = 1` (`df_16_2_2`), the companion
  theorem `dvr_ideal_pow_quot_finrank_canonical` additionally proves `IsScalarTower R F V`, showing
  that the constructed `F`-vector space structure is the canonical quotient action induced from `R`.
- **Complete subgroup lattice of `QD` (Figure 2, `main.tex:1123-1240`)**: The explicit generating
  sets in `df2511Ans` (`A₀ = ⟨σ⁴, τ σ²⟩`, `A₁ = ⟨σ²⟩`, `A₂ = ⟨σ τ⟩`, `A₃ = ⟨τ σ⟩`, `A₄ = ⟨σ² τ⟩`,
  `A₅ = ⟨σ⁴ τ⟩`) satisfy both `df_2_5_11_1` and `df_2_5_11_2`, and `df_2_5_11_complete_lattice`
  further verifies that all 15 vertices of Figure 2 are pairwise distinct and exhaust `Subgroup QD`.
