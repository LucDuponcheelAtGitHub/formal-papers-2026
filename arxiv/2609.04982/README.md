# From Matrices to Morphisms II: Examples of Computational Categories in MATLAB and Octave

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nelson Martins-Ferreira, *From Matrices to Morphisms II: Examples of Computational Categories in MATLAB and Octave* (`arXiv:2609.04982v1`).

## Formalization Notes

Formalization notes for Nelson Martins-Ferreira, *From Matrices to Morphisms II: Examples of Computational Categories in MATLAB and Octave* (`arXiv:2609.04982v1`, `matrix2morphismII.tex`). All counterexamples and amended statements below are formalized under standard Lean axioms in `namespace Papers.arxiv_2609_04982`.

### 1. Quotient Equivalence on Morphisms of `Cols` (`matrix2morphismII.tex:302–411`)

- **Note**: In Section 3 ("The Category $\mathbf{Cols}$", `matrix2morphismII.tex:316–325`), a morphism $T : A \to B$ is defined simply as an $m_B \times m_A$ matrix $T$ for which there exists $F$ satisfying $B F = T A$, and `matrix2morphismII.tex:399–408` states that $Q : \mathbf{Cols} \to \mathbf{M1}$ and $I : \mathbf{M1} \to \mathbf{Cols}$ form an equivalence via an isomorphism $I(Q(A)) = I_{\operatorname{size}(A,2)} \to A$ for every object $A$.
- **Formal counterexample (`Papers.arxiv_2609_04982.ColsRawObj`)**: For the $3 \times 2$ full-column-rank matrix `colsCounterexampleMat K` ($A = \begin{bsmallmatrix} 1 & 0 \\ 0 & 1 \\ 0 & 0 \end{bsmallmatrix}$ of rank $2$), without identifying matrices agreeing on the column space $\mathrm{Col}(A)$:
  1. `QRaw_not_faithful` (`QRaw_not_faithful_witness`): $I_3$ and $\operatorname{diag}(1,1,0)$ are distinct endomorphisms $A \to A$ in `ColsRawObj K` with identical image $I_2$ under `QRaw`.
  2. `IRaw_QRaw_iso_isEmpty` (`QRaw_comp_IRaw_iso_id_isEmpty`): any composite of a $3 \times 2$ morphism $I_2 \to A$ and a $2 \times 3$ morphism $A \to I_2$ has rank at most $2 < 3 = \operatorname{rank}(I_3)$, so `IRaw (QRaw A)` is not isomorphic to $A$ in `ColsRawObj K`.
- **Adjusted formulation (`Papers.arxiv_2609_04982.ColsObj`)**: Identifying raw morphisms $T_1, T_2 : A \to B$ whenever $T_1 A = T_2 A$ (`colsHomSetoid`, matching the informal discussion at `matrix2morphismII.tex:334, 743`) yields a well-defined category `ColsObj K` and an equivalence `colsEquivM1 : ColsObj K ≌ M1Obj K` with `colsI_comp_colsQ` and `colsQCompColsIIso`.

### 2. Dimension Separation in `Rep(C) = Fin(C)/~` (`matrix2morphismII.tex:569–596, 634–643`)

- **Note**: Section 4 defines `Fin(C)` from an embedding $\operatorname{emb} : (\mathbb{N}, \le) \to \mathbf{C}$ and identifies the object set of $\operatorname{Rep}(\mathbf{C}) = \operatorname{Fin}(\mathbf{C})/{\sim}$ with $\mathbb{N}$ (and $\mathbb{N} \sqcup \{V\}$ for $\operatorname{Rep}(\mathbf{C}, V)$) without explicitly requiring that $\operatorname{emb}(n) \not\cong \operatorname{emb}(m)$ for $n \neq m$.
- **Formal counterexample (`Papers.arxiv_2609_04982.singletonRowsFunctor`)**: Even when $\operatorname{emb} : (\mathbb{N}, \le) \to \mathbf{C}$ is a faithful, injective-on-objects functor—witnessed by `singletonRowsFunctor : ℕ ⥤ RowsObj ℕ` sending $n$ to the $1 \times 1$ matrix $[n]$ (`singletonRowsFunctor_faithful`, `singletonRowsFunctor_obj_injective`)—`not_skeletal_repCat_singletonRows` shows `RepCatObj singletonRowsFunctor.obj` is not skeletal, `subsingleton_skeleton_finCat_singletonRows` shows `Skeleton (FinCatObj singletonRowsFunctor.obj)` has only one object, and `skeleton_finCat_equiv_repCat_singletonRows_isEmpty` shows no bijection exists between `Skeleton (FinCatObj singletonRowsFunctor.obj)` and `RepCatObj singletonRowsFunctor.obj`.
- **Formalization**: Requiring `SeparatesDimensions emb` (`∀ ⦃n m⦄, Nonempty (emb n ≅ emb m) → n = m`) is both necessary and sufficient for `RepCatObj emb` and `RepWithObj emb V` to be skeletal (`skeletal_repCat_iff`, `skeletal_repWith_iff`), yielding `repToFinIsSkeleton` and `repWithIsSkeletonOfFinWith`.

### 3. Coequalizer Equation `td = tc = t` (`matrix2morphismII.tex:2184`)

- **Note**: In Appendix B ("Split coequalizers of reflexive pairs", `matrix2morphismII.tex:2178–2185`), for a parallel pair $d, c : E \rightrightarrows n$, the maximal-representative endomorphism $t : n \to n$ is written to satisfy $t d = t c = t$.
- **Formal counterexample (`Papers.arxiv_2609_04982.repMax_comp_d_ne_repMax_counterexample`)**: First, $d : E \to n$ and $t : n \to n$ do not share a domain unless $E = n$; second, even when $E = n = 2$ and $d = c = s = [1, 0]$ is a surjective reflexive pair (with common section $s$), `repMax d c = id`, so `repMax d c ∘ d = [1, 0] ≠ repMax d c`.
- **Formalization**: In `RelationsAndClosure.lean`, `repMax_comp_eq` proves the true coequalizing equation $t \circ d = t \circ c$ alongside idempotence `repMax_idem` ($t \circ t = t$), `coeqSplitCoequalizer` exhibits `coeqProj d c` as a split coequalizer of $(t, \mathrm{id}_n)$, `coeqIsColimit` proves `coeqProj d c` is a colimit coequalizer of $(d, c)$ in `FintypeCat.Skeleton.{0}`, and `coeqSplitCoequalizerOfSection` / `coeqSplitCoequalizerOfPairRel` identify when $(d, c, \mathrm{coeqProj}\, d\, c)$ itself is split.

### 4. Non-Injectivity and 52-Bit Range of `x^♯` on `[0.5, 1)` (`matrix2morphismII.tex:2296–2348`)

- **Note**: Appendix C ("A Boolean Algebra on the Dyadic Interval", `matrix2morphismII.tex:2296–2348`) considers $x^\sharp = \lfloor (x - 0.5)\cdot 2^{53} \rfloor$ on the real interval $[0.5, 1)$, asserting that $x^\sharp$ ranges over $\{0, \dots, 2^{53}-1\}$ and that bitwise operations (`bitand`, `bitor`, `bitcmp(x^♯, 53)`) equip $[0.5, 1)$ with a finite Boolean algebra isomorphic to $\{0,1\}^{53}$.
- **Formal counterexamples**:
  1. `not_injOn_dyadicSharp_Ico`, `exists_rawMeet_self_ne`, `not_booleanAlgebra_Ico_rawMeet`: `dyadicSharp` maps both $1/2$ and $1/2 + 2^{-54}$ in $[1/2, 1)$ to $0$, so idempotence `rawMeet x x = x` fails on non-grid points of $[1/2, 1)$.
  2. `dyadicSharp_lt_two_pow_52`, `not_surjOn_dyadicSharp_Ico`, `rawCompl_half_not_mem_Ico`: since $0 \le x - 1/2 < 1/2$ on $[1/2, 1)$, one always has $0 \le (x - 1/2)\cdot 2^{53} < 2^{52}$ (matching IEEE 754's 52-bit mantissa), so $2^{52}$ is never attained on $[1/2, 1)$ and the 53-bit complement `rawCompl (1/2) = 3/2 - 2^{-53}` leaves $[1/2, 1)$.
- **Adjusted formulation (`Papers.arxiv_2609_04982.DyadicGrid`)**: Restricting to the discrete dyadic grid `{1/2 + k / 2^scale | k < 2^bits}` gives a genuine finite `BooleanAlgebra` order-isomorphic to `Fin bits → Bool` (`dyadicGridOrderIsoFunBool`), yielding:
  - `DyadicHalfUnit := DyadicGrid 52 53` inside $[1/2, 1)$ using `dyadicSharp` and the 52-bit complement `rawCompl52` (`card = 2^52`);
  - `DyadicGrid53 := DyadicGrid 53 53` inside $[1/2, 3/2)$ using `dyadicSharp` and the 53-bit complement `rawCompl` (`card = 2^53`);
  - `DyadicHalfUnit53 := DyadicGrid 53 54` inside $[1/2, 1)$ with step size $2^{-54}$ (`card = 2^53`).

## Source & Attribution

- **Title**: *From Matrices to Morphisms II: Examples of Computational Categories in MATLAB and Octave*
- **Author(s)**: Nelson Martins-Ferreira
- **Copyright**: Copyright © 2026 Nelson Martins-Ferreira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.04982 (`arXiv:2609.04982v1`); arXiv math.CT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, functors, equivalences, universal properties, closure theorems, and counterexamples in `Papers/arxiv_2609_04982/` are formally proved in `namespace Papers.arxiv_2609_04982` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building directly on `Mathlib` canonical carriers (`FintypeCat.Skeleton`, `CategoryTheory.Skeleton`, `IsSkeletonOf`, `FGModuleCat`, `Matrix.rank`, `Matrix.GeneralLinearGroup`, `Quaternion`, `Relation`, `SetRel`, `CategoryTheory.RelCat`, `IsSplitCoequalizer`, `PullbackCone`, `MonoFactorisation`, `BitVec`).

Four statement discrepancies in the compiled source text were identified, witnessed by formal counterexamples, and paired with adjusted formulations in `## Formalization Notes`:
1. Unquotiented `Cols` ambient matrices fail `Q` faithfulness and `I ∘ Q ≅ Id` (repaired by quotienting morphisms by their action on column spaces `Col(A)`).
2. `Rep(C) = Fin(C)/~` requires dimension separation `emb n ≅ emb m → n = m` (`SeparatesDimensions emb`).
3. The coequalizer identity `td = tc = t` fails in general even for reflexive surjective pairs (repaired to `t ∘ d = t ∘ c`, `t ∘ t = t`, and the genuine coequalizer `IsColimit`).
4. The quantization map $x \mapsto x^\sharp = \lfloor (x - 0.5)\cdot 2^{53} \rfloor$ on all real $x \in [0.5, 1)$ is non-injective and satisfies $x^\sharp < 2^{52}$ rather than $2^{53}$ (repaired via `DyadicGrid`, giving both the 52-bit IEEE 754 algebra on `[1/2, 1)` and the 53-bit algebra on `[1/2, 3/2)` or step $2^{-54}$).

Sections 2 and Appendix A covering MATLAB/Octave floating-point syntax and plotting commands contain informal programming tutorial material outside formal theorem scope (with the overflow inequality $2^{32}\cdot 2^{32} > 2^{53}$ and the concrete indexing and sparse-matrix examples verified in Lean).

## Module Map

- [MatrixCategories.lean](Papers/arxiv_2609_04982/MatrixCategories.lean) — Section 3: `Idx` (`FintypeCat.Skeleton.{0}` bridge), `M1Obj`, `M2Obj`, `M2 ≌ M1ᵒᵖ`, transpose self-duality, bounded-dimension overflow, `ColsRawObj` (with counterexample) and repaired `ColsObj ≌ M1Obj`, `RowsObj ≌ Idx`, and the Appendix A indexing example.
- [ComputationalCategories.lean](Papers/arxiv_2609_04982/ComputationalCategories.lean) — Section 4: abstract `Fin(C)`, `Rep(C)`, `Fin(C, V)`, `Rep(C, V)`, skeletality criterion `SeparatesDimensions` (with `singletonRowsFunctor` counterexample), and computational categories of finite type and type `V`.
- [ComputationalExamples.lean](Papers/arxiv_2609_04982/ComputationalExamples.lean) — Section 4 Examples 4.1–4.2 (`FinSet`, `Vect^{fd}`), Example 4.4 (`Idx + ∞ ≌ FinVecObj` and `Aut (∞ + m) ≃* GL_m(K)`), and Section 5 (`QuatSubsetCat`, `Fin(QuatSubsetCat) ⥤ RowsObj ℝ`, `Rep(QuatSubsetCat) ≌ Idx`, and `Rep(QuatSubsetCat, ℍ)` hom-sets).
- [IdxLimits.lean](Papers/arxiv_2609_04982/IdxLimits.lean) — Appendix B: subobjects (`find`), monotone quotients (`cumsum`), `ismember` factorization test, column-major `ind2sub`/`sub2ind` binary products, binary coproducts, general and monomorphism pullbacks, equalizers with the 6-element example, and `unique` split-epi/mono image factorizations in `FintypeCat.Skeleton.{0}`.
- [RelationsAndClosure.lean](Papers/arxiv_2609_04982/RelationsAndClosure.lean) — Section 6.2 (`RelIdxObj`, horizontal Boolean composition, `SpanIdxObj`, `findFunctor`/`sparseFunctor`, `RelIdxObj ≌ SimpleSpanIdxObj`, transitive closure fixed-point and `n ≤ 2^k` iterative squaring), Appendix A sparse-matrix example, and Appendix B equivalence closure and coequalizer construction (with counterexample for `td = tc = t`).
- [GraphConstruction.lean](Papers/arxiv_2609_04982/GraphConstruction.lean) — Section 6.1 image factorizations in `RowsObj` and `Fin n → ℍ[ℝ]`, and Section 7 `graph` construction (`unique` image factorization, `ismember` categorical pullback, internal graph `(s, t)`, `Adj`, `Edges`, and the 3-cycle quaternionic example).
- [DyadicBooleanAlgebra.lean](Papers/arxiv_2609_04982/DyadicBooleanAlgebra.lean) — Appendix C: `dyadicSharp` quantization bounds and non-injectivity/complement-range counterexamples on `[1/2, 1)`, parametric `DyadicGrid` Boolean algebra (`DyadicHalfUnit`, `DyadicGrid53`, `DyadicHalfUnit53`) order-isomorphic to `Fin bits → Bool`, and the binary expansion identity $1/2 = \sum_{n \ge 0} 2^{-(n+2)}$.
