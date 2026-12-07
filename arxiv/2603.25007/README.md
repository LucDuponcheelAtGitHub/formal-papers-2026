# Bollobás-Type Inequalities for Subspaces via Weight Invariance (`arXiv:2603.25007`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every theorem, lemma, corollary, definition, and open problem in Zhiyi Liu, Lihua Feng, and Tingzeng Wu, *Bollobás-type inequalities for subspaces via weight invariance* (`LiuZY0322.tex`).

All theorems and witnesses in this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *Bollobás-type inequalities for subspaces via weight invariance*
- **Author(s)**: Zhiyi Liu, Lihua Feng, Tingzeng Wu
- **Copyright**: Copyright © 2026 Zhiyi Liu, Lihua Feng, Tingzeng Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.25007 (`arXiv:2603.25007v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- `Papers/arxiv_2603_25007.lean`: root export module re-exporting all three submodules.
- `Papers/arxiv_2603_25007/TuzaSets.lean`:
  - `theorem_1_2` (`Theorem \ref{B65}`): Bollobás's set-pairs inequality.
  - `theorem_1_10` (`Theorem \ref{T89}`): the paper's combinatorial weight-invariance proof of Tuza's weak Bollobás `d`-tuple inequality for sets.
  - `exists_weakBollobasTuple_sets_witness`: concrete `d = 3`, `n = 2`, `m = 4` witness.
- `Papers/arxiv_2603_25007/DirectSumPairs.lean`:
  - `theorem_1_4` (Alon `Theorem (Alon \cite{A851})`): uniform `r`-partitioned skew Bollobás bound for sets.
  - `lemma_2_2` (`Lemma \ref{thm1}`): Hegedűs–Frankl `2 ^ finrank ℝ V` bound for skew Bollobás subspace systems.
  - `theorem_2_1` (`Theorem \ref{adt1}`): Wu–Li–Lu–Feng uniform homogeneous product-binomial bound over internal direct sums.
  - `theorem_1_7` (`Theorem \ref{main}`): weight-invariance inequality for homogeneous skew Bollobás subspace pairs over an internal direct sum decomposition `V = ⨁ k, W k`.
  - `corollary_1_8` (`Corollary \ref{cor1}`): sharpened set-partition skew Bollobás inequality deduced from `theorem_1_7` via coordinate subspaces.
  - `theorem_1_5` (`Theorem \ref{Y26}`): Yue's partitioned skew Bollobás inequality deduced via `corollary_1_8` and weighted AM–GM.
  - `exists_directSum_skewBollobas_pairs_witness`: concrete strictly skew `2 + 2` direct-sum witness on `Fin 4 → ℝ`.
- `Papers/arxiv_2603_25007/TuzaSubspaces.lean`:
  - `lemma_2_3_part1` (`Lemma \ref{Y262}` (i)): multinomial cardinality bound for uniform skew Bollobás subspace `d`-tuples.
  - `lemma_2_3_part2` (`Lemma \ref{Y262}` (ii)): general exponential bound `Fintype.card ι ≤ d ^ Module.finrank ℝ V` (`0 < d`).
  - `theorem_1_12` (`Theorem \ref{main2}`): weight-invariance proof of Tuza's weighted inequality for skew Bollobás subspace `d`-tuple systems.
  - `WeakTuzaSubspacesProblem` (`Problem`, `LiuZY0322.tex:576-584`): `Prop` formulation of the open problem for weak Bollobás subspace tuples, plus `_def`/`_iff` lemmas and `weakTuzaSubspacesProblem_of_skew`.
  - `exists_skewBollobasTuple_subspaces_witness`: concrete strictly skew `d = 2`, `n = 2`, `m = 4` witness on `Fin 2 → ℝ`.
- Shared reusable library modules in `PaperLib`:
  - `PaperLib.Combinatorics.FormalizedPaper.SetPair`: `Finset.IsCrossDisjointPairs` and Bollobás's inequality.
  - `PaperLib.Combinatorics.SetFamily.SkewBollobas.Defs`: `Finset.IsOrderedSkewBollobas`, `Submodule.IsBollobasSystem`, `Submodule.IsSkewBollobasSystem`.
  - `PaperLib.Combinatorics.SetFamily.SkewBollobas.Partitioned`: Alon's partitioned skew Bollobás theorem.
  - `PaperLib.Combinatorics.SetFamily.SkewBollobas.Tuples`: `Finset.IsWeakBollobasTuple`, `Submodule.IsSkewBollobasTuple`, `Submodule.IsWeakBollobasTuple`, and rank characterizations.
  - `PaperLib.Combinatorics.SetFamily.SkewBollobas.GenericProjection`: generic linear projections over infinite fields, exterior-power wedge criteria, and triangular pairing linear independence.
  - `PaperLib.Combinatorics.SetFamily.SkewBollobas.PairBounds`: `2 ^ dim V` and homogeneous direct-sum product-binomial bounds for skew Bollobás subspace pairs.
  - `PaperLib.Combinatorics.SetFamily.SkewBollobas.TupleBounds`: multinomial and `d ^ dim V` bounds for skew Bollobás subspace `d`-tuples.

## Formalization Notes

- In `Theorem \ref{T89}` (`LiuZY0322.tex:232`), the display prints `p_r^{|A_i^{(\ell)}|}` inside `\prod_{\ell=1}^d`, an unbound index typographical slip resolved unambiguously as `p_\ell` by the abstract (`LiuZY0322.tex:71`) and proof (`LiuZY0322.tex:464`).
- In `Lemma \ref{Y262}` (ii) (`LiuZY0322.tex:523`), "$d$-tuples" follows the standing positive-integer index convention `[d]` (`0 < d`), which is required when `dim V ≥ 1` (since `1 > 0 ^ dim V`) and is automatically entailed in `Theorem \ref{main2}` by `∑ ℓ : Fin d, p ℓ = 1`.

Paper: Zhiyi Liu, Lihua Feng, Tingzeng Wu, *Bollobás-type inequalities for subspaces via weight invariance*, [`arXiv:2603.25007`](https://arxiv.org/abs/2603.25007) (`LiuZY0322.tex`).

## Verification

Verified on `HEAD` with zero warnings and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `lake build` and touched `PaperLib.Combinatorics.SetFamily.SkewBollobas.*` leaves
- `lake exe runLinter --no-build`
- `lake exe module-system`
- `lake exe axioms --module`
