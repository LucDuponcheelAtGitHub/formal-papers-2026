# Nilpotency and Frattini Theory for Transposed Poisson Algebras (`arXiv:2604.25586`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Jiarou Jin and Yanyong Hong, *"Nilpotency and Frattini theory for
transposed Poisson algebras"* (`arXiv:2604.25586v2`, DOI `10.1142/s0219498828500144`), proved from
scratch under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero unproved
obligations and zero custom axioms.

## Overview

A **transposed Poisson algebra** `(P, ·, [·, ·])` over a field `𝔽` (`char(𝔽) ≠ 2`) consists of a
commutative associative algebra `P_A = (P, ·)` and a Lie algebra `P_L = (P, [·, ·])` linked by the
transposed Leibniz identity

$$2 z \cdot [x, y] = [z \cdot x, y] + [x, z \cdot y] \qquad (\forall\, x, y, z \in P),$$

dual to the classical Poisson Leibniz law. Viewing `(P, ·, [·, ·])` as a dialgebra equipped with two
bilinear operations, Jin and Hong develop its nilpotency, radical, Frattini, and socle theory:

1. **Preliminaries and Idempotents (§2)**: Derived and lower central series (`A^(n)`, `A^n`),
   supersolvability of finite-dimensional nilpotent transposed Poisson algebras (`nil-supersol`),
   the one-sided lower central recurrence `A^(k+1) = A · A^k + [A, A^k]` (`nildefi1`), ideal
   stability of `I^k`, `I^(k)`, `[B, C]`, `Ann_P(I)`, `Ann_L(I)`, and associative Engel subspaces
   `E_P^A(a)` (`idealpro1`–`idealpro3`), and idempotent identities `e · [x, y] = [e · x, e · y]` and
   `P_e Q_e = Q_e P_e = Q_e` together with induced multiplicative Hom-Lie structures
   (`idempotentlpro`, `idempotentcor`).
2. **Engel Theory, Constructions, and Nilpotent Radicals (§3)**: Equivalence of dialgebra nilpotency
   with simultaneous associative and Lie nilpotency via operator-word inversion reduction
   (`Engelthm`), the finite-dimensional operator Engel theorem (`realEngelthm`), closure of
   nilpotent ideals under sum and existence of the nilpotent radical `Nil(P)`, tensor-product and
   derivation-bracket constructions (`construct1`, `construct2`), annihilation of nilpotent ideals
   by minimal ideals inside them (`minimalideal-Annlem`), nilpotency of `[P, P]` in
   finite-dimensional Lie-nilpotent transposed Poisson algebras (`Lienil-assonil`), and equality
   `Nil(P) = Nil_A(P)` (`N=N_A`).
3. **Frattini Theory and Socles (§4)**: Upper and lower bounds `Ann_P(P) ∩ P^1 ⊆ F(P) ⊆ P^1`
   (`Fpro1`, `F(P)lower bounds`), associative nilpotency of subideals modulo `F(P)` and of the
   Frattini ideal `φ(P)` (`Frattiniideallem`, `Frattiniidealthm`), normalizer subalgebras and
   `F(P) = φ(P) = J(P)` for nilpotent algebras (`normalizerlem`, `nil-all`), Peirce decompositions
   when all maximal subalgebras are ideals (`allthm1`, `allcor1`), equivalence `P nilpotent ↔
   F(P) = P^1` for finite-dimensional Lie-nilpotent transposed Poisson algebras (`nilFP`,
   `FP-Pnil`), Frattini series and index bounds `F_i ⊆ P^(i)` and `f ≤ d`, zero-socle equalities
   `Zsoc(P) = Nil(P) = Ann_P(Soc(P))` when `φ(P) = 0` (`freethm2`), Frattini-free complements to
   minimal abelian ideals and `Zsoc(P)` (`freelem3`, `freethm3`, `freecor1`), and Lie-abelian
   complements `P = Nil_A(P) ∔ U` with `[U, U] = 0` (`freecor2`).

Every theorem is proved using `PaperLib.Algebra.TransposedPoisson.Basic`
(`LinearMap.IsTransposedPoissonBracket`) over general fields `[Field K] [NeZero (2 : K)]` (removing
the paper's algebraic closure / characteristic-zero restriction in Proposition `nil-supersol`).

## Module Architecture

| Module | Contents |
|---|---|
| `Papers/arxiv-2604.25586.lean` | Root umbrella module re-exporting all submodules |
| `Papers/arxiv-2604.25586/Defs.lean` | `DialgebraSubalgebra`, `DialgebraIdeal`, `QuotientDialgebra`, `bilinSpan`, `IsPrincipalIdempotent`, principal idempotent existence |
| `Papers/arxiv-2604.25586/SeriesDefs.lean` | `derivedSeries`, `lowerCentralSeries`, `IsSupersolvable`, `annihilator`, `normalizer`, `engelA`, `engelL`, `frattiniSubalgebra`, `frattiniIdeal`, `frattiniSeries`, `frattiniIndex`, `nilRadical`, `socle`, `zeroSocle` |
| `Papers/arxiv-2604.25586/BasicProperties.lean` | Section 2 results: `nil-supersol`, `nildefi1`, `idealpro1`, `idealpro2`, `idealpro3` (repaired), `idempotentlpro`, Hom-Lie corollary, `idempotentcor` |
| `Papers/arxiv-2604.25586/Nilpotency.lean` | Section 3.1 Engel theory: `Engelthm`, `realEngelthm`, sum of nilpotent ideals and unique maximal nilpotent ideal |
| `Papers/arxiv-2604.25586/Constructions.lean` | Section 3.1 constructions: tensor products (`construct1`) and derivation brackets (`construct2`) |
| `Papers/arxiv-2604.25586/NilpotentRadicals.lean` | Section 3.2 radical theory: `minimalideal-Annlem`, `Lienil-assonil`, Remark 3.9, `N=N_A` |
| `Papers/arxiv-2604.25586/FrattiniBasic.lean` | Section 4.1 & Lemma 4.17: maximal subalgebra existence, Remark 4.2, `Fpro1`, `F(P)lower bounds`, `Frattiniideallem`, `Frattiniidealthm`, `Frattiniideallem1` |
| `Papers/arxiv-2604.25586/FrattiniNilpotent.lean` | Section 4.2: `normalizerlem`, `nil-all`, `allthm1`, Remark 4.12, `allcor1`, `nilFP`, `F(P)lower bounds-Nil`, Frattini series/index bounds, `FP-Pnil` |
| `Papers/arxiv-2604.25586/Socles.lean` | Section 4.3: `freethm2`, `freelem3` (repaired), `freethm3`, `freecor1`, `freecor2` |
| `Papers/arxiv-2604.25586/Examples.lean` | All concrete examples, remarks, and sharpness/non-vacuity witnesses across Sections 2–4 |
| `Papers/arxiv-2604.25586/Counterexamples.lean` | Counterexamples to omitted hypotheses in `idealpro3`, `Fpro1` (c)–(d), and `Frattiniideallem1` |
| `Papers/arxiv-2604.25586/CuspCounterexample.lean` | Cusp-curve algebra counterexample to omitted finite-dimensionality in `freelem3` |

## Complete TeX-to-Lean Correspondence

Note: `Jin_Hong_4_27__arxiv.tex:L89` defines `\newcommand{\delete}[1]{}`, so raw `\begin{...}`
counts in the `.tex` file differ slightly from compiled PDF numbering after line 377. Both the raw
TeX index and source label / line ranges are listed below for complete traceability.

| TeX Item (Raw / PDF) | Label & Source Lines (`Jin_Hong_4_27__arxiv.tex`) | Lean Declaration(s) |
|---|---|---|
| Section 1 (`IsTrivialTransposedPoisson`) | L109–111 | `Papers.arxiv_2604_25586.IsTrivialTransposedPoisson` |
| Definition 2.1 | `Definition_2.1`, L330–342 | `Papers.arxiv_2604_25586.derivedSeries`, `Papers.arxiv_2604_25586.IsDialgebraSolvable`, `Papers.arxiv_2604_25586.lowerCentralSeries`, `Papers.arxiv_2604_25586.IsDialgebraNilpotent` |
| Definition 2.2 | `Definition_2.2`, L344–350 | `Papers.arxiv_2604_25586.IsSupersolvable` |
| Proposition 2.3 | `nil-supersol`, L357–359 | `Papers.arxiv_2604_25586.isSupersolvable_of_isDialgebraNilpotent`, `Papers.arxiv_2604_25586.isSupersolvable_of_nilpotent` |
| Proposition 2.6 (PDF 2.4) | `nildefi1`, L391–393 | `Papers.arxiv_2604_25586.lowerCentralSeries_succ_eq`, `Papers.arxiv_2604_25586.isDialgebraSolvable_of_isDialgebraNilpotent` |
| Proposition 2.7 (PDF 2.5) | `idealpro1`, L431–433 | `Papers.arxiv_2604_25586.lowerCentralSeriesIdeal`, `Papers.arxiv_2604_25586.derivedSeriesIdeal` |
| Proposition 2.8 (PDF 2.6) | `idealpro2`, L452–454 | `Papers.arxiv_2604_25586.brIdeal` |
| Remark 2.9 / `\delete{ex}` (PDF Rmk 2.7) | L465–480 | `Papers.arxiv_2604_25586.RmkProdTP`, `Papers.arxiv_2604_25586.rmkProd_mul_top_not_ideal` |
| Definition 2.11 (PDF 2.8) | `Definition_2.11`, L485–491 | `Papers.arxiv_2604_25586.annihilator`, `Papers.arxiv_2604_25586.normalizer` |
| Definition 2.12 (`\delete{}`) | `Definition_2.12`, L494–496 | `Papers.arxiv_2604_25586.normalizer`, `Papers.arxiv_2604_25586.normalizer_def` |
| Remark 2.13 (PDF 2.9) | `Ann_L`, L497–499 | `Papers.arxiv_2604_25586.annihilatorIdeal`, `Papers.arxiv_2604_25586.annL`, `Papers.arxiv_2604_25586.annA`, `Papers.arxiv_2604_25586.engelA`, `Papers.arxiv_2604_25586.engelL` |
| Proposition 2.14 (PDF 2.10) | `idealpro3`, L501–503 | `Papers.arxiv_2604_25586.annLIdeal`, `Papers.arxiv_2604_25586.engelAIdeal`, `Papers.arxiv_2604_25586.counterexample_idealpro3_subalgebra` |
| Remark 2.15 (PDF 2.11) | L509–515 | `Papers.arxiv_2604_25586.ex2_engelL_e1_not_subalgebra` |
| Proposition 2.16 (PDF 2.12) | `idempotentlpro`, L519–521 | `Papers.arxiv_2604_25586.idempotent_mul_br` |
| Corollary 2.18 (`\delete{}`) | `Corollary_2.18`, L547–549 | `Papers.arxiv_2604_25586.IsHomLieAlgebra`, `Papers.arxiv_2604_25586.isHomLieAlgebra_leftMulOp` |
| Corollary 2.19 (PDF 2.13) | `idempotentcor`, L552–554 | `Papers.arxiv_2604_25586.leftMulOp_comp_leftBrOp_idempotent`, `Papers.arxiv_2604_25586.leftBrOp_comp_leftMulOp_idempotent` |
| Theorem 3.1 | `Engelthm`, L567–569 | `Papers.arxiv_2604_25586.isDialgebraNilpotent_iff_assoc_and_lie`, `Papers.arxiv_2604_25586.isDialgebraNilpotent_subalgebra_iff_assoc_and_lie` |
| Corollary 3.2 | `realEngelthm`, L592–594 | `Papers.arxiv_2604_25586.isDialgebraNilpotent_iff_forall_ops_nilpotent` |
| Corollary 3.4 (PDF 3.4) | `Corollary_3.4`, L606–608 | `Papers.arxiv_2604_25586.isDialgebraNilpotent_sup_ideal`, `Papers.arxiv_2604_25586.existsUnique_maximal_nilpotent_ideal` |
| Proposition 3.5 | `construct1`, L623–625 | `Papers.arxiv_2604_25586.tpTensorBr_isTransposedPoissonBracket`, `Papers.arxiv_2604_25586.isDialgebraNilpotent_tensorProduct`, `Papers.arxiv_2604_25586.isDialgebraSolvable_tensorProduct` |
| Proposition 3.6 | `construct2`, L644–646 | `Papers.arxiv_2604_25586.derivBr_isTransposedPoissonBracket`, `Papers.arxiv_2604_25586.isDialgebraNilpotent_derivBr_iff`, `Papers.arxiv_2604_25586.isDialgebraSolvable_derivBr_iff` |
| Lemma 3.7 | `minimalideal-Annlem`, L669–671 | `Papers.arxiv_2604_25586.minimalIdeal_le_annihilator` |
| Theorem 3.8 | `Lienil-assonil`, L685–687 | `Papers.arxiv_2604_25586.isDialgebraNilpotent_derivedLieIdeal` |
| Remark 3.9 | L700–706 | `Papers.arxiv_2604_25586.annL_top_le_annA_derivedLie`, `Papers.arxiv_2604_25586.annA_derivedLie_ne_bot_of_isLieNilpotent` |
| Corollary 3.10 | `N=N_A`, L708–710 | `Papers.arxiv_2604_25586.assocNilRadicalIdeal`, `Papers.arxiv_2604_25586.isDialgebraNilpotent_assocNilRadical`, `Papers.arxiv_2604_25586.nilRadical_toSubmodule_eq_assocNilRadical` |
| Example 3.11 | L721–727 | `Papers.arxiv_2604_25586.Ex311TP`, `Papers.arxiv_2604_25586.ex311_nilRadical_eq_assocNilRadical` |
| Definition 4.1 | `Definition_4.1`, L739–741 | `Papers.arxiv_2604_25586.frattiniSubalgebra`, `Papers.arxiv_2604_25586.frattiniIdeal` |
| Remark 4.2 | L742–744 | `Papers.arxiv_2604_25586.exists_one_dim_subalgebra_of_isAssocNilpotent`, `Papers.arxiv_2604_25586.exists_one_dim_subalgebra_of_not_isAssocNilpotent`, `Papers.arxiv_2604_25586.exists_nontrivial_coatom_of_one_lt_finrank` |
| Proposition 4.3 | `Fpro1`, L748–756 | `Papers.arxiv_2604_25586.frattiniSubalgebra_le_derived`, `Papers.arxiv_2604_25586.frattiniIdeal_le_derived`, `Papers.arxiv_2604_25586.maxIdealInf_le_derived`, `Papers.arxiv_2604_25586.eq_top_of_sup_frattiniSubalgebra_eq_top`, `Papers.arxiv_2604_25586.not_le_frattiniSubalgebra_iff_exists_lt_top_sup_eq_top`, `Papers.arxiv_2604_25586.counterexample_Fpro1_c`, `Papers.arxiv_2604_25586.counterexample_Fpro1_d` |
| Proposition 4.4 | `F(P)lower bounds`, L764–766 | `Papers.arxiv_2604_25586.annihilator_inf_derived_le_frattiniSubalgebra` |
| Example 4.5 | `ex0`, L774–785 | `Papers.arxiv_2604_25586.Ex0TP`, `Papers.arxiv_2604_25586.ex0_frattini_bounds_coincide` |
| Lemma 4.6 | `Frattiniideallem`, L789–791 | `Papers.arxiv_2604_25586.isAssocNilpotent_of_isSubideal_quotient` |
| Theorem 4.7 | `Frattiniidealthm`, L809–811 | `Papers.arxiv_2604_25586.isAssocNilpotent_frattiniIdeal` |
| Lemma 4.8 | `normalizerlem`, L821–823 | `Papers.arxiv_2604_25586.normalizerSubalgebra` |
| Theorem 4.9 | `nil-all`, L844–846 | `Papers.arxiv_2604_25586.maximal_subalgebra_is_ideal_of_nilpotent`, `Papers.arxiv_2604_25586.frattiniIdeal_toSubalgebra_eq_frattiniSubalgebra_of_nilpotent`, `Papers.arxiv_2604_25586.frattiniIdeal_eq_maxIdealInf_of_nilpotent` |
| Example 4.10 | `ex2`, L381–388, L853–859, L965 | `Papers.arxiv_2604_25586.Ex2TP`, `Papers.arxiv_2604_25586.ex2_isSupersolvable`, `Papers.arxiv_2604_25586.ex2_unique_coatom_and_not_nilpotent`, `Papers.arxiv_2604_25586.ex2_frattiniSubalgebra_eq_derived` |
| Theorem 4.11 | `allthm1`, L862–864 | `Papers.arxiv_2604_25586.isAssocNilpotent_or_idempotent_decomp_of_coatom_ideal` |
| Remark 4.12 | `allthmremark1`, L878–880 | `Papers.arxiv_2604_25586.oneSubIdempotentIdeal_of_coatom_ideal` |
| Corollary 4.13 | `allcor1`, L882–884 | `Papers.arxiv_2604_25586.coatom_is_ideal_iff_nilpotent_or_principal_decomp` |
| Example 4.14 | `ex5`, L896–902, L1007 | `Papers.arxiv_2604_25586.Ex5TP`, `Papers.arxiv_2604_25586.ex5_e1_isPrincipalIdempotent`, `Papers.arxiv_2604_25586.ex5_internalDirectSum_and_socles` |
| Theorem 4.15 | `nilFP`, L906–908 | `Papers.arxiv_2604_25586.frattiniSubalgebra_eq_derived_of_nilpotent` |
| Lemma 4.17 (PDF 4.16) | `Frattiniideallem1`, L930–932 | `Papers.arxiv_2604_25586.le_frattiniSubalgebra_of_ideal_le_subalgebra_frattini`, `Papers.arxiv_2604_25586.counterexample_Frattiniideallem1` |
| Corollary 4.18 (PDF 4.17) | `F(P)lower bounds-Nil`, L934–936 | `Papers.arxiv_2604_25586.derived_nilRadical_le_inf_frattiniSubalgebra`, `Papers.arxiv_2604_25586.nilRadical_inf_frattiniSubalgebra_le_frattiniIdeal` |
| Definition 4.19 (PDF 4.18) | `Definition_4.19`, L947–949 | `Papers.arxiv_2604_25586.frattiniSeries`, `Papers.arxiv_2604_25586.frattiniIndex`, `Papers.arxiv_2604_25586.frattiniIndex_le_finrank` |
| Corollary 4.20 (PDF 4.19) | `Corollary_4.20`, L953–955 | `Papers.arxiv_2604_25586.frattiniSeries_le_derivedSeries_of_nilpotent`, `Papers.arxiv_2604_25586.frattiniIndex_le_solvableIndex_of_nilpotent` |
| Theorem 4.21 (PDF 4.20) | `FP-Pnil`, L967–969 | `Papers.arxiv_2604_25586.isDialgebraNilpotent_of_frattiniSubalgebra_eq_derived` |
| Definition 4.22 (PDF 4.21) | `Definition_4.22`, L995–998 | `Papers.arxiv_2604_25586.socle`, `Papers.arxiv_2604_25586.zeroSocle` |
| Theorem 4.23 (PDF 4.22) | `freethm2`, L1003–1005 | `Papers.arxiv_2604_25586.zeroSocle_le_nilRadical`, `Papers.arxiv_2604_25586.nilRadical_le_annihilator_socle`, `Papers.arxiv_2604_25586.zeroSocle_eq_nilRadical_eq_annihilator_socle` |
| Lemma 4.24 (PDF 4.23) | `freelem3`, L1009–1012 | `Papers.arxiv_2604_25586.exists_compl_subalgebra_of_abelian_ideal_inf_frattiniIdeal_eq_bot`, `Papers.arxiv_2604_25586.counterexample_freelem3` |
| Theorem 4.25 (PDF 4.24) | `freethm3`, L1016–1018 | `Papers.arxiv_2604_25586.exists_frattiniFree_compl_of_minimal_abelian_ideal` |
| Corollary 4.26 (PDF 4.25) | `freecor1`, L1048–1050 | `Papers.arxiv_2604_25586.exists_frattiniFree_compl_zeroSocle` |
| Corollary 4.27 (PDF 4.26) | `freecor2`, L1058–1060 | `Papers.arxiv_2604_25586.exists_lieAbelian_compl_assocNilRadical` |

## Formalization Notes

### Note on PDF Proposition 2.10 (TeX Proposition 2.14, `idealpro3`)

In `Jin_Hong_4_27__arxiv.tex:L501-503` (`arXiv:2604.25586v2`), Proposition `idealpro3` (compiled PDF
Proposition 2.10) states that for any subalgebra `B` of a transposed Poisson algebra `P` and any
`a ∈ P`, both `Ann_L(B)` and `E_P^A(a)` are ideals of `P`. While `E_P^A(a)` is an ideal for all
`a ∈ P` (`Papers.arxiv_2604_25586.engelAIdeal`), `Ann_L(B)` need not be an ideal when `B` is
merely a subalgebra: in the `2`-dimensional affine Lie algebra `ℚ e₁ ⊕ ℚ e₂` with `[e₁, e₂] = e₂`
and zero associative product, `B = ℚ e₁` is a subalgebra whose Lie centralizer `Ann_L(B) = ℚ e₁`
fails to be an ideal (`Papers.arxiv_2604_25586.counterexample_idealpro3_subalgebra` in
`Counterexamples.lean`). In all downstream applications in the paper (`Remark 3.9` on `Ann_L(P)` and
Section 3.2 on ideals), `B` is an ideal of `P`; under that natural hypothesis `Ann_L(I)` is an
ideal of `P` (`Papers.arxiv_2604_25586.annLIdeal` in `BasicProperties.lean`).

### Note on Proposition 4.3 (`Fpro1`) Parts (c) and (d)

In `Jin_Hong_4_27__arxiv.tex:L748-756` (`arXiv:2604.25586v2`), parts `(a)` and `(b)` of Proposition
`Fpro1` hold in arbitrary dimension (`frattiniSubalgebra_le_derived`, `frattiniIdeal_le_derived`,
`maxIdealInf_le_derived`), whereas parts `(c)` and `(d)` invoke the existence of maximal subalgebras
containing proper subalgebras and therefore require finite dimensionality (implicit from the cited
finite-dimensional Lie/dialgebra Frattini references `[3, 31, 32]`). In infinite dimension, the
non-unital `ℚ`-algebra `OpenUnitRatAlg` generated by `(0, 1) ∩ ℚ` in `ℚ[X_q]` satisfies
`OpenUnitRatAlg^2 = OpenUnitRatAlg` and admits no maximal subalgebras, so `F(P) = P`, yielding
explicit counterexamples (`Papers.arxiv_2604_25586.counterexample_Fpro1_c` and
`Papers.arxiv_2604_25586.counterexample_Fpro1_d` in `Counterexamples.lean`). Adding
`[FiniteDimensional K P]` restores both claims
(`Papers.arxiv_2604_25586.eq_top_of_sup_frattiniSubalgebra_eq_top` and
`Papers.arxiv_2604_25586.not_le_frattiniSubalgebra_iff_exists_lt_top_sup_eq_top` in
`FrattiniBasic.lean`).

### Note on PDF Lemma 4.16 (TeX Lemma 4.17, `Frattiniideallem1`) and PDF Corollary 4.17 (TeX Corollary 4.18, `F(P)lower bounds-Nil`)

In `Jin_Hong_4_27__arxiv.tex:L930-936` (`arXiv:2604.25586v2`), Lemma `Frattiniideallem1` (compiled
PDF Lemma 4.16, quoted from Towers `[31, Lemma 3.1]`, where dialgebras are finite-dimensional
throughout) and its consequence Corollary `F(P)lower bounds-Nil` (compiled PDF Corollary 4.17) omit
the ambient finite-dimensionality hypothesis. In infinite dimension, the semidirect dialgebra
`End_ℚ(OpenUnitRatAlg) × OpenUnitRatAlg` contains the ideal `I = {0} × OpenUnitRatAlg` with
`C = I`, `I ≤ F(C) = C`, and `I ≰ F(P)`
(`Papers.arxiv_2604_25586.counterexample_Frattiniideallem1` in `Counterexamples.lean`). Both
results hold under `[FiniteDimensional K P]`
(`Papers.arxiv_2604_25586.le_frattiniSubalgebra_of_ideal_le_subalgebra_frattini` in
`FrattiniBasic.lean`, and `Papers.arxiv_2604_25586.derived_nilRadical_le_inf_frattiniSubalgebra` /
`Papers.arxiv_2604_25586.nilRadical_inf_frattiniSubalgebra_le_frattiniIdeal` in
`FrattiniNilpotent.lean`).

### Note on PDF Lemma 4.23 (TeX Lemma 4.24, `freelem3`)

In `Jin_Hong_4_27__arxiv.tex:L1009-1012` (`arXiv:2604.25586v2`), Lemma `freelem3` (compiled PDF
Lemma 4.23, quoted from Towers `[31, Lemma 3.6]`, where finite dimensionality is a standing
convention) omits finite dimensionality of the dialgebra `A`. In infinite dimension, the maximal
ideal `t ℚ[t]` of the cusp-curve coordinate ring `t ℚ[t] = ℚ[t², t³] ⊂ ℚ[t]` (with zero Lie
bracket) has `φ(A) = 0`, and its abelian ideal `B = t² ℚ[t]` satisfies `B ∩ φ(A) = 0` yet admits no
subalgebra complement in `A` (`Papers.arxiv_2604_25586.counterexample_freelem3` in
`CuspCounterexample.lean`). Adding `[FiniteDimensional R Q]` restores the lemma in full generality
(`Papers.arxiv_2604_25586.exists_compl_subalgebra_of_abelian_ideal_inf_frattiniIdeal_eq_bot` in
`Socles.lean`), matching its finite-dimensional applications in PDF Theorems 4.22 and 4.24.

### Note on Uncompiled `\delete{...}` Blocks in TeX Source

Line 89 of `Jin_Hong_4_27__arxiv.tex` defines `\newcommand{\delete}[1]{}` to suppress draft remarks,
examples, and `Definition 2.12` (`L494-496`, an earlier draft of the normalizer definition superseded
by `Definition 2.11` at `L485-491`) as well as `Corollary 2.18` (`L547-549`, multiplicative Hom-Lie
algebra structure induced by `P_e`). All valid mathematical content in those blocks (including the
Hom-Lie structure `Papers.arxiv_2604_25586.isHomLieAlgebra_leftMulOp` and draft examples) is
formalized alongside the compiled statements.

## Source & Attribution

- **Source work:** Jiarou Jin and Yanyong Hong, *"Nilpotency and Frattini theory for transposed
  Poisson algebras"*, `arXiv:2604.25586` (`v2`), <https://arxiv.org/abs/2604.25586>, *Journal of
  Algebra and Its Applications* (2026), DOI:
  <https://doi.org/10.1142/s0219498828500144>.
- **Copyright & source license:** Dedicated to the public domain by the authors under **CC0 1.0
  Universal (CC0 1.0)** (<https://creativecommons.org/publicdomain/zero/1.0/>; full legal text at
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>), provided without warranties of
  any kind.
- **Adapted work & modifications:** Adapted as an AI-generated Lean 4 formalization in
  `Papers/arxiv-2604.25586*`; modifications include translation of all definitions, lemmas,
  propositions, theorems, corollaries, examples, and remarks into Lean 4, generalization of base
  fields where applicable, and formalization of explicit counterexamples and repaired hypotheses
  documented in `## Formalization Notes` above. No endorsement by the original authors is implied.
- **Formalization license:** Licensed under `Apache-2.0` (see
  `Papers/arxiv-2604.25586/formalization.yaml`).
