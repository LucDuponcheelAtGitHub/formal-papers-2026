# Variance of Vector Fields — Definition and Properties (`arXiv:2601.05382v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jacky Cresson and Jordy Palafox, *Variance of vector fields -- Definition and properties* (`arXiv:2601.05382v1`, 2026), carried out under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Verification Summary

- All definitions, constructions, intermediate lemmas, theorems, remarks, and explicit tables from Sections 2–6 of `main.tex` are formalized inside `namespace Papers.arxiv_2601_05382` on canonical `Mathlib` and `PaperLib` carriers (`MvPowerSeries (Fin d) ℂ`, `Derivation ℂ (MvPowerSeries (Fin d) ℂ) (MvPowerSeries (Fin d) ℂ)`, `List.shuffleWords`, `List.wordConv`, and `Derivation.semisimplePart`/`Derivation.nilpotentPart` on finite-dimensional jet quotients).
- Confirmed mathematical errata in the preprint (sign conventions for infinitesimal conjugation, the external-letter claim in Theorem 1 when `c ∉ A(X)`, the omitted linear term `X_lin` in the mould expansion of `X_dia`, the intermediate remark `Var_c(I^•) = 0`, and Table 1/Table 2 entries in Lemma 3) are documented with compiling counterexamples and sharp repaired theorems in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Section | Contents |
| :--- | :--- | :--- |
| [Papers/arxiv_2601_05382.lean](Papers/arxiv_2601_05382/) | — | Umbrella module exporting all 14 leaf modules |
| [VectorFields.lean](Papers/arxiv_2601_05382/VectorFields.lean) | §2 | `FormalSeries`, `FormalVF`, `weight`, `IsPreparedIndex`, `linearVF`, `IsHomogDeriv`, `RaisesDeg`, `PreparedVF`, Lie bracket identities |
| [OpSeries.lean](Papers/arxiv_2601_05382/OpSeries.lean) | §2 | Formal operator power series `OpSeries`, `expOp`, `expAdSeries`, Hadamard's lemma (`expNeg_mul_const_mul_exp`), and resonant vanishing |
| [InfinitesimalAuto.lean](Papers/arxiv_2601_05382/InfinitesimalAuto.lean) | §2 | Formal automorphisms `expDeriv`, derivation conjugation `conjDeriv`, infinitesimal conjugation `infConj`, and exact finite Hadamard expansion |
| [WordOps.lean](Papers/arxiv_2601_05382/WordOps.lean) | §§3–6.2 | Finite-length word combinatorics (`wordsOfLen`, `wordsUpTo`), subsequence/shuffle duality, and Remark 1 weight-grouped operators `weightOp` (`F_ω`) |
| [Moulds.lean](Papers/arxiv_2601_05382/Moulds.lean) | §§3, 6.1 | Associative unital `ℂ`-algebra `Mould α`, `letterMould` (`I_c`), `unitMould` (`I`), and nilpotency on empty-vanishing moulds |
| [MouldSymmetry.lean](Papers/arxiv_2601_05382/MouldSymmetry.lean) | §§3, 6.1 | `IsAlternal`, `IsSymmetral`, `expMould`, symmetrality of `expMould` on alternal moulds, and conjugation preservation |
| [UniversalMould.lean](Papers/arxiv_2601_05382/UniversalMould.lean) | §3 | Weight tuples, `IsUniversal` / `IsUniversalOn`, and the linearization mould `naMould` (`Na^•`) |
| [MouldAction.lean](Papers/arxiv_2601_05382/MouldAction.lean) | §3 | `act`, anti-multiplicativity `act_mul`, derivation representation `actDeriv`, and algebra endomorphism representation `actAlgHom` |
| [VarianceOps.lean](Papers/arxiv_2601_05382/VarianceOps.lean) | §5 | Forward/backward contractions `conf?`/`conb?`, `varMould` (`Var_c`), `nablaMould` (`∇`), Theorem 2 (`varMould_mul`), Theorem 3 (`sum_varMould_eq_nablaMould`), and mould counterexample |
| [VectorFieldVariance.lean](Papers/arxiv_2601_05382/VectorFieldVariance.lean) | §4 | `homogPart`, `actEps`, `varVF`, variance expansion (`coeff_actEps_expansion`), Theorem 1 (`varVF_eq_act_varMould`, `varVF_eq_act_varMouldOnce`), and 2D vector-field counterexample |
| [NilpotentMould.lean](Papers/arxiv_2601_05382/NilpotentMould.lean) | §6.1 | Duhamel formula, inductive universal prenormalization `preNormP`/`preNormQ`/`preNormR`/`nilMould`/`diaMould`, and Theorem 4 (`varMould_nilMould`, `nablaMould_nilMould`) |
| [JordanDecomposition.lean](Papers/arxiv_2601_05382/JordanDecomposition.lean) | §6.1 | Jet-ring Jordan–Chevalley decomposition `diaPart`/`nilPart`, commutativity, chart invariance (`diaPart_conjDeriv`, `nilPart_conjDeriv`), and uniqueness |
| [NilpotentBridge.lean](Papers/arxiv_2601_05382/NilpotentBridge.lean) | §6.1 | Prenormalization `preNormAuto`, mould expansions of `X_nil`/`X_dia`, formal linearizability of `X_dia`, and geometric variance proof of Theorem 4 |
| [ExplicitNil.lean](Papers/arxiv_2601_05382/ExplicitNil.lean) | §6.2 | Overdetermined variance equations Eqs. (103)–(106), Remark 1 non-injectivity witness, Lemmas 1–3 with repairs and counterexamples |

## Source & Attribution

- **Title**: *Variance of vector fields -- Definition and properties*
- **Author(s)**: Jacky Cresson, Jordy Palafox
- **Copyright**: Copyright © 2026 Jacky Cresson, Jordy Palafox (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.05382 (`arXiv:2601.05382v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Mathematical discrepancies identified while formalizing Jacky Cresson and Jordy Palafox, *Variance of vector fields -- Definition and properties* (`arXiv:2601.05382v1`, `main.tex`) under the standing conventions of the paper.

### 1. Infinitesimal conjugation sign convention (Section 2, lines 158–195; Section 4, lines 332–341)

- **Source text**:
  - Lines 158–163 define `exp(θ)(Y) = ∑_{r ≥ 0} (1/r!) ad_θ^r(Y)` with `ad_θ(Y) = [Y, θ] = Yθ - θY`, while line 189 defines `X_ε = U_{ε,c} X U_{ε,c}^{-1}` with `U_{ε,c} = exp(ε B_c)` and line 332 writes `X_ε = X + ε [B_c, X] + o(ε²)`.
  - Line 340 writes `[B_c, X_lin] = ω(c) B_c`.
- **Discrepancy**:
  - Expanding `U X U⁻¹ = exp(ε B_c) X exp(-ε B_c)` yields `X + ε (B_c X - X B_c) + o(ε²) = X + ε [B_c, X] + o(ε²) = ∑ (1/r!) (-ad_{ε B_c})^r(X)`, whereas `exp(θ)(Y) = ∑ (1/r!) ad_θ^r(Y)` with `ad_θ(Y) = [Y, θ]` equals `U⁻¹ Y U = exp(-θ) Y exp(θ)` (and has first-order term `[X, B_c]`).
  - Furthermore, for `X_lin = ∑ λ_i x_i ∂_i` and homogeneous `B_n` of multidegree `n` (`B_n(x^m) = β_{n,m} x^{n+m}`), direct differentiation gives `[X_lin, B_n] = ω(n) B_n` (`[B_c, X_lin] = -ω(c) B_c`). Thus the sign `ω(c)` in line 340 matches the `[X, B_c]` (`U⁻¹ X U`) convention while lines 189 and 332 use the opposite sign `[B_c, X]` (`U X U⁻¹`).
- **Lean counterexample, verification & resolution**:
  - `exists_counterexample_infConj_sign` (`InfinitesimalAuto.lean`) gives an explicit 2D prepared witness (`lam = ![1, -1]`, `c = ![1, 0]`, `Bc = x₀² ∂₀ ≠ 0`, `weight lam c = 1 ≠ 0`) proving `⁅Bc, linearVF lam⁆ ≠ weight lam c • Bc` and showing the `ε¹`-coefficient of `exp(ε Bc) ∘ X_lin ∘ exp(-ε Bc)` differs from `(expAdSeries Bc.toLinearMap (linearVF lam).toLinearMap).coeff 1`.
  - `IsHomogDeriv.lie_linearVF` (`VectorFields.lean`) proves `⁅linearVF lam, D⁆ = weight lam n • D` (so `⁅D, linearVF lam⁆ = -weight lam n • D`).
  - `expNeg_mul_const_mul_exp` (`OpSeries.lean`) and `coeff_infConj` (`InfinitesimalAuto.lean`) prove `exp(-ε B) X exp(ε B) = ∑_{r ≥ 0} (r!)⁻¹ ε^r (adRight B)^r(X)` with `adRight B X = ⁅X, B⁆`, making all variance signs in `VectorFieldVariance.lean` and `NilpotentBridge.lean` algebraically consistent (`U_{ε,c} X U_{ε,c}⁻¹` is recovered as `infConj (-ε)`).

### 2. Theorem 1 external-letter vanishing claim (`c ∉ A(X)`) and `D(c)` definition (Section 4, Eqs. (25), (30), (34); `main.tex` lines 290, 317–319, 352)

- **Source text**:
  - Theorem 1 (Section 4, Eqs. (25) and (30); `main.tex` lines 290 and 317–319) states:
    `Var_c(X_{M,A}) = ∑_{n ∈ A_c^*} Var_c(M)^n B_n`, and "Moreover, if `c ∉ A(X)` and `n` contains at least two times the letter `c` then `Var_{c,i}(M)^n = 0`" (and hence `Var_c(M)^n = 0` on `main.tex` line 430).
  - Eq. (34) (`main.tex` line 352) defines `D(c) = {n ∈ A : c - n ∈ A}`.
- **Discrepancy**:
  - `Var_{c,i}(M)^n` depends solely on `M` and the word `n`, and need not vanish on words containing `c` at least twice even when `M` is universal and alternal. Moreover, in `Var_c(X_{M,A})`, the differential operators `B_{n_r} ⋯ B_{n_1}` with `B_c` inserted once at position `i` are precisely the words in `(A ∪ {c})^*` containing `c` **exactly once** (as in Eq. (41), `main.tex` line 392); words containing `c` two or more times do not appear in the `ε^1` coefficient `Var_c(X_{M,A})` when `c ∉ A(X)` and `B_c ≠ 0`.
  - In Eq. (34) (`main.tex` line 352), since `[B_c, B_m]` has multidegree `m + c`, contributing to multidegree `n ∈ A` requires `n = m + c`, i.e. `n - c ∈ A` (as used in Eqs. (35) and (39) via `B_{n - c}`) rather than `c - n ∈ A`.
- **Lean counterexamples & sharp repair**:
  - `Mould.exists_counterexample_varAt_notMem_alphabet` (`VarianceOps.lean`) exhibits a universal alternal mould `M` (with `F₂(x) = x₀ - x₁`, `F₃(x) = x₀ - 2x₁ + x₂`), letters `c ≠ a`, and `ω(c) = 1, ω(a) = 0` such that `Var_{c,0}(M)^{[c,a,c]} = 2 ≠ 0` and `Var_c(M)^{[c,a,c]} = 4 ≠ 0`.
  - `exists_counterexample_varVF_notMem_alphabet` (`VectorFieldVariance.lean`) realizes this at the vector-field level in dimension `d = 2` (`a = (0,1)`, `c = (1,0) ∉ A(X)`, `B_a = x₀ x₁ ∂₀`, `B_c = x₀ x₁ ∂₁`), proving `varVF X c hc Bc hBc M ≠ act (Function.update X.term c Bc) (Mould.varMould (weight X.eig) c M)`.
  - `varVF_eq_act_varMould` proves Eq. (25) (`main.tex` line 290) faithfully when `c ∈ X.alphabet` and `Bc = X.term c`; `varVF_eq_act_varMouldOnce` proves the sharp general identity for arbitrary `c` using `Mould.varMouldOnce` (restricting `varMould` to words of `c`-multiplicity `1`).

### 3. Omitted linear term in the mould expansion of `X_{dia}` (Section 6.1, Eq. (79); `main.tex` line 631)

- **Source text**:
  - Eq. (79) (`main.tex` line 631) states `X_{dia} = ∑_{n ∈ A^*} Dia^n B_n` (paired with `X_{nil} = ∑_{n ∈ A^*} Nil^n B_n`), followed by `I^• = Dia^• + Nil^•` (Eq. (80), `main.tex` line 638).
- **Discrepancy**:
  - Under the paper's conventions (`X = X_{lin} + ∑_{n ∈ A^*} I^n B_n` with `I^∅ = 0` and `Nil^∅ = 0`), `Dia^∅ = 0`, so every term `Dia^n B_n` has total degree shift `≥ 1` (`RaisesDeg`) and zero linear part. Whenever `X_{lin} ≠ 0`, `X_{dia}` equals `X_{lin} + ∑_{n ∈ A^*} Dia^n B_n` rather than `∑_{n ∈ A^*} Dia^n B_n`.
- **Lean counterexample & sharp repair**:
  - `exists_counterexample_diaPart_mould_erratum` (`NilpotentBridge.lean`) constructs a non-degenerate 2D prepared vector field `X` (`eig = ![1, 0]`, nonzero nonlinear term `x₀ x₁ ∂₀` at prepared index `(0, 1)`) and proves `diaPart X.totalOp X.preservesVarsIdeal_totalOp ≠ actDeriv X.term X.isHomogFamily_term (Mould.diaMould (weight X.eig)) (Mould.isAlternal_diaMould (weight X.eig))`.
  - `diaPart_preparedVF_eq_linearVF_add_actDeriv` (`NilpotentBridge.lean`) proves the exact identity `diaPart X.totalOp X.preservesVarsIdeal_totalOp = linearVF X.eig + actDeriv X.term X.isHomogFamily_term (Mould.diaMould (weight X.eig)) ...`.

### 4. Intermediate claim `Var_c(I^•) = 0` when `ω(c) = 0` (Section 6.1, Eqs. (99), (101), (102); `main.tex` lines 744–778)

- **Source text**:
  - `main.tex` line 771 states: "If `c` is such that `ω(c) = 0` then `Var_c(I^•) = 0`", and deduces Eq. (101) (`main.tex` line 773): `Var_c(I^•) - I_c^• × I^• + I^• × I_c^• = 0`.
- **Discrepancy**:
  - From Eq. (99) (`main.tex` line 744), `Var_c(I^•)^{[c, m]} = 1 ≠ 0` and `Var_c(I^•)^{[m, c]} = -1 ≠ 0` whenever `m ≠ c`, regardless of whether `ω(c) = 0`. These off-diagonal entries cancel directly against `-(I_c^• × I^•) + (I^• × I_c^•)`, so the deduced identity Eq. (101) and `Var_c(Dia^•) = I_c^• × Dia^• - Dia^• × I_c^•` (Eq. (102), `main.tex` line 778) remain exact even though `Var_c(I^•) ≠ 0`.
- **Lean counterexample & repair**:
  - `Mould.exists_counterexample_varMould_unitMould_ne_zero` (`VarianceOps.lean`) exhibits `ω = 0`, `c = 0`, `m = 1` proving `varMould ω c (unitMould ℤ) [c, m] = 1`, `varMould ω c (unitMould ℤ) [m, c] = -1`, and `varMould ω c (unitMould ℤ) ≠ 0`.
  - `Mould.varMould_unitMould` (`VarianceOps.lean`) establishes the exact piecewise formula Eq. (99), `Mould.varMould_unitMould_of_weight_zero` proves Eq. (101), and `Mould.varMould_diaMould_of_weight_zero` (`NilpotentMould.lean`) proves Eq. (102).

### 5. Lemma 3 Table 1 and Table 2 omissions and sign error (Section 6.2, `main.tex` lines 937–1021)

- **Source text**:
  - Table 1 (`main.tex` line 945): `ω = (ω', ω, -ω')` with `ω ≠ 0, ω' ≠ 0, ω + ω' ≠ 0` gives `Nil^• = 0`.
  - Table 1 (`main.tex` line 946): `ω = (ω, -ω, ω')` with `ω ≠ 0, ω' ≠ 0, ω + ω' ≠ 0` gives `Nil^• = ω⁻¹ ω'⁻¹`.
  - Table 1 (`main.tex` line 950): `ω = (ω, 0, 0)` with `ω ≠ 0` gives `Nil^• = ω⁻²`.
  - Table 2 (`main.tex` lines 958–969): lists resonant words `(0,0,0) ↦ 0`, `(0,ω,-ω) ↦ -ω⁻²`, `(ω,0,-ω) ↦ 2ω⁻²`, `(ω,-ω,0) ↦ -ω⁻²` without stating `ω ≠ 0` on rows 2–4 and without listing the case `ω₁, ω₂, ω₃ ≠ 0` with `ω₁ + ω₂ + ω₃ = 0`.
- **Discrepancies**:
  1. **Table 1, Row 3**: omits the hypothesis `ω ≠ ω'`. When `ω = ω'`, `ω₂ + ω₃ = 0`, so `Nil^{[n₁,n₂]} = 0` while `Nil^{[n₂,n₃]} = -ω⁻¹`, yielding `Nil^{ω,ω,-ω} = -ω⁻² ≠ 0` (also noted at `2ω⁻²` vs `-2ω⁻²` in `main.tex` line 984 for `(ω₁, ω₂, -ω₂)` with `ω₁ = -ω₂`).
  2. **Table 1, Row 4**: omits the hypothesis `ω ≠ ω'`. When `ω = ω'`, `ω₂ + ω₃ = 0`, so `Nil^{[n₂,n₃]} = ω⁻¹` while `Nil^{[n₁,n₂]} = -ω⁻¹`, yielding `Nil^{ω,-ω,ω} = 2ω⁻² ≠ ω⁻²`.
  3. **Table 1, Row 8**: `Nil^{(ω, 0, 0)} = ω⁻¹ (Nil^{(0, 0)} - Nil^{(ω, 0)}) = ω⁻¹ (0 - ω⁻¹) = -ω⁻²`, whereas `main.tex` line 950 states `+ω⁻²` (`main.tex` line 979 in the proof also misstates `Nil^{n₁ n₂} = -ω₁⁻¹` instead of `ω₁⁻¹`).
  4. **Table 2**: rows 2–4 require `ω ≠ 0`, and when `ω₁, ω₂, ω₃ ≠ 0` satisfy `ω₁ + ω₂ + ω₃ = 0`, Eq. (103) gives `Nil^{ω₁, ω₂, ω₃} = -ω₁⁻¹ ω₃⁻¹`.
- **Lean counterexamples & repairs (`ExplicitNil.lean`)**:
  - `counterexample_lemma3_row3` proves `nilMould id [(1 : ℂ), 1, -1] = -1 ≠ 0` (`lemma3_nonres_row3` proves `0` under `w ≠ w'`, and `lemma3_nonres_row3_eq` proves `-(w ^ 2)⁻¹` at `w = w'`).
  - `counterexample_lemma3_row4` proves `nilMould id [(1 : ℂ), -1, 1] = 2 ≠ (1 : ℂ)⁻¹ * 1⁻¹` (`lemma3_nonres_row4` proves `w⁻¹ * w'⁻¹` under `w ≠ w'`, and `lemma3_nonres_row4_eq` proves `2 * (w ^ 2)⁻¹` at `w = w'`).
  - `counterexample_lemma3_row8` proves `nilMould id [(1 : ℂ), 0, 0] = -1 ≠ ((1 : ℂ) ^ 2)⁻¹` (`lemma3_nonres_row8` proves `-(w ^ 2)⁻¹` for all `w ≠ 0`).
  - `exists_prepared_counterexample_lemma3_errata` realizes all three counterexamples on `d = 2` with `λ = (1, -1)` and prepared indices `(2,1)`, `(1,2)`, `(1,1)`.
  - `lemma3_res_row2`..`lemma3_res_row4` carry `w ≠ 0`, and `lemma3_res_all_nonzero` establishes `-((ω n₁)⁻¹ * (ω n₃)⁻¹)` when `ω₁, ω₂, ω₃ ≠ 0` and `ω₁ + ω₂ + ω₃ = 0`.
