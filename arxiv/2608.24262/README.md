# Weighted Alternating Tree Automata

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Olle Torstensson, *Weighted Alternating Tree Automata* (`arXiv:2608.24262`, DOI: `10.4204/EPTCS.451.20`, AFL 2026), proved unconditionally under standard Lean axioms in `namespace Papers.arxiv_2608_24262`.

## Source & Attribution

- **Title**: *Weighted Alternating Tree Automata*
- **Author(s)**: Olle Torstensson
- **Copyright**: Copyright © 2026 Olle Torstensson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.24262 (`arXiv:2608.24262v1`); DOI: https://doi.org/10.4204/EPTCS.451.20
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

Every definition, example, lemma, proposition, claim, theorem, and corollary in `main.tex` is formalized in `Papers/arxiv_2608_24262/` and re-exported by `Papers/arxiv_2608_24262.lean`, built on `Mathlib` (`MvPolynomial`, `Subsemiring`, `Matrix.vandermonde`, `Finset`, `Fintype`). In addition, all three external literature results cited in the paper's proofs — Kostolányi–Mišún (2018, Theorem 7.1), Grabolle (2023, Proposition 5.3), and Borchardt (2006, Lemma 3) — are proved from first principles under standard Lean axioms.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2608_24262.lean` | Root export module importing all submodules below |
| `Papers/arxiv_2608_24262/Defs.lean` | Core definitions: `RankedAlphabet`, `Tree`, `TreeWithVars`, `IsLocallyFinite`, `BoolSemiring`, `WTA`, `WATA`, `TwoModeWATA`, `IsInitialNormalized`, `IsDegreeAtMostOne`, `IsNormalized`, `IsPolWTA`, `Rec`, `RecAlt`, `RecPol`, language operations, and `TreeHom` / `applyHom` / `invHomImage` |
| `Papers/arxiv_2608_24262/NormalForms.lean` | Example 3.2 (`exSimpleWATA`), Lemma 3.4, Lemma 3.5, normalized WATA, and Theorem 3.7 (`exists_twoModeWata_iff_isRecAlt`) |
| `Papers/arxiv_2608_24262/PolWTA.lean` | Example 4.2 (`exFactorialWATA`, `exFactorial_not_recPol`) and Proposition 4.3 (`recPol_nat_ssubset_recAlt_nat`, `exists_commSemiring_recPol_ssubset_recAlt`) |
| `Papers/arxiv_2608_24262/Closure.lean` | Proposition 5.1(a)–(d), Claim 5.4.1, Theorem 5.4, Proposition 6.1, Theorem 6.2, Borchardt (2006) Lemma 3 (`rec_closed_ringHom`), and Proposition 6.3 |
| `Papers/arxiv_2608_24262/LocallyFiniteAux.lean` | Forward direction of Theorem 4.1 (`locallyFinite_recAlt_subset_rec`), power-injectivity criterion, positive Hankel determinant criterion, `sqWATA`, `mulWATA`, and Case 1 (`Nat.cast` injective) |
| `Papers/arxiv_2608_24262/LocallyFiniteIdem.lean` | Power localization `LocPow`, idempotent corner `IdemSub`, and additively idempotent non-recognizability (`not_pow_inj_of_idempotent_rec`) |
| `Papers/arxiv_2608_24262/LocallyFinite.lean` | Grothendieck ring reduction, Killer / Preorder Shift / Sum lemmas, Theorem 4.1 (`rec_eq_recAlt_iff_isLocallyFinite`), and Corollary 6.4 (`invHomImage_rec_eq_rec_iff_isLocallyFinite`) |
| `Papers/arxiv_2608_24262/BoolPolyGrowth.lean` | `BoolPoly` exponent-support arithmetic (`expSupp`, `polyHi`, `polyLo`) and simultaneous max-plus / min-plus walk quasilinearity (`maxWalk_and_minWalk_eventually_quasilinear`) |
| `Papers/arxiv_2608_24262/BoolPolyIterAux.lean` | Growth-rate predicates (`IsZeroSeq`, `IsSuperlinearSeq`, `IsAffineSeq`, `SatisfiesTrichotomy`), 3-class stability, active dependency closure (`depRel_iterPoly_subset`), and 1-step transfer (`boolPoly_eval_trichotomy`) |
| `Papers/arxiv_2608_24262/BoolPolyIter.lean` | Iterated polynomial growth-rate trichotomy (`boolPoly_iter_trichotomy`) |
| `Papers/arxiv_2608_24262/HomNonClosure.lean` | Example 5.2 (`homLang1`, `homLang2`, `exHom1WATA`, `exTreeHom`, `homLang2_not_recAlt`) and Proposition 5.3 (`exists_commSemiring_not_closed_detRelabeling`) |

## Correspondence with Source Paper (`arXiv:2608.24262`)

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2608_24262` |
| :--- | :--- |
| Section 2: Ranked alphabets, trees, trees with variables (L156–166) | `RankedAlphabet`, `RankedAlphabet.maxRank`, `RankedAlphabet.IsStringAlphabet`, `Tree`, `TreeWithVars`, `TreeWithVars.eval`, `TreeWithVars.subst`, `TreeWithVars.IsLinearOn`, `TreeWithVars.IsNonDeletingOn` |
| Section 2: Locally finite semirings, `𝔹` (L170–175) | `IsLocallyFinite`, `BoolSemiring`, `isLocallyFinite_boolSemiring` |
| Section 2: Weighted tree automata & `Rec(K)` (L185–191) | `WeightedTreeLang`, `WTA`, `WTA.evalState`, `WTA.lang`, `IsRec`, `Rec` |
| Definition 3.1 (`def:wata`, L199–211) | `WATA`, `WATA.evalState`, `WATA.lang`, `IsRecAlt`, `RecAlt` |
| Example 3.2 (`ex:simple`, L214–217) | `monadicAlphabet`, `monadicTree`, `exSimpleWATA`, `exSimpleWATA_lang`, `exSimpleWATA_isPolWTA`, `exSimple_not_rec` |
| Section 3.1: Initial-polynomial normalized WATA (L226) | `WATA.IsInitialNormalized` |
| Lemma 3.4 (`lem:normalized`, L228–243) | `exists_initialNormalized_wata` |
| Lemma 3.5 (`lem:degree1`, L247–260) | `WATA.IsDegreeAtMostOne`, `WATA.IsNormalized`, `exists_degreeAtMostOne_wata`, `exists_normalized_wata` |
| Definition 3.6 (Section 3.2, L267–282) | `TwoModeWATA`, `TwoModeWATA.evalState`, `TwoModeWATA.lang` |
| Theorem 3.7 (`thm:diff-sem-same-class`, L286–340) | `twoModeWata_to_wata`, `wata_to_twoModeWata`, `exists_twoModeWata_iff_isRecAlt` |
| Section 4: `Rec(K) ⊆ Rec_pol(K) ⊆ Rec_alt(K)` (L346, L370) | `WTA.toWATA`, `WATA.IsPolWTA`, `IsRecPol`, `RecPol`, `rec_subset_recPol`, `recPol_subset_recAlt`, `rec_subset_recAlt` |
| Theorem 4.1 (`thm:eq-iff-loc-fin`, L350–368) | `locallyFinite_recAlt_subset_rec`, `rec_eq_recAlt_iff_isLocallyFinite` |
| Example 4.2 (`ex:wata-vs-pol-wta`, L372–384) | `exFactorialWATA`, `exFactorialWATA_lang`, `exFactorial_not_recPol` |
| Proposition 4.3 (`prop:pol-wta-weaker`, L388–391) | `recPol_nat_ssubset_recAlt_nat`, `exists_commSemiring_recPol_ssubset_recAlt` |
| Section 5.1: Basic operations (L401–415) | `langAdd`, `langHadamard`, `langSMul`, `topConcat` |
| Proposition 5.1(a)–(d) (`prop:closure-*`, L419–456) | `recAlt_closed_add`, `recAlt_closed_hadamard`, `recAlt_closed_smul`, `recAlt_closed_topConcat` |
| Section 5.2: Tree homomorphisms & `χ(h)(L)` (L461–468) | `TreeHom`, `TreeHom.eval`, `TreeHom.IsLinear`, `TreeHom.IsNonDeleting`, `TreeHom.IsProductive`, `TreeHom.IsDetRelabeling`, `TreeHom.IsDetRelabeling.finite_preimage`, `applyHom` |
| Example 5.2 (`ex:nonclosure-homom`, L473–491) | `BoolPoly`, `homAlpha1`, `homAlpha2`, `homLang1`, `homLang2`, `exHom1WATA`, `exHom1WATA_lang`, `homLang1_isRecAlt`, `exTreeHom`, `exTreeHom_isDetRelabeling`, `applyHom_exTreeHom_homLang1`, `homLang2_not_recAlt` |
| Proposition 5.3 (Section 5.2, L495–497) | `exists_commSemiring_not_closed_detRelabeling` |
| Section 5.3: Inverse tree homomorphisms `HOM ; C` (L502) | `invHomImage` |
| Claim 5.4.1 (`claim:closed-inv-homom-helper`, L539–580) | `WATA.evalTreeWithVars`, `WATA.eval_evalTreeWithVars` |
| Theorem 5.4 (`thm:closed-inv-homom`, L508–582) | `WATA.pullbackHom`, `WATA.lang_pullbackHom`, `recAlt_closed_invHom`, `invHomImage_recAlt_subset` |
| Proposition 6.1 (`prop:decomp`, L590–632) | `recAlt_decomp`, `recAlt_subset_invHomImage_rec` |
| Theorem 6.2 (`thm:characterization`, L635–644) | `recAlt_eq_invHomImage_rec` |
| Proposition 6.3 (`prop:semiring-homom`, L652–669) | `rec_closed_ringHom`, `recAlt_closed_ringHom` |
| Corollary 6.4 (Section 6, L673–678) | `invHomImage_rec_eq_rec_iff_isLocallyFinite` |

## Implementation Notes

- **Two-mode WATA conversion (Theorem 3.7)**: In the WATA-to-two-mode-WATA direction (`wata_to_twoModeWata`), each product state `p_{(m, σ)}` carries the monomial `m` projected onto the specific child index `j` (rather than reusing a single global monomial across all `k` children simultaneously), ensuring that the simultaneous structural induction (claims (i)–(ii)) holds cleanly for symbols of arbitrary rank `k ≥ 0`.
- **Self-contained proofs of cited results**:
  - For the "only if" direction of Theorem 4.1 (`rec_eq_recAlt_iff_isLocallyFinite`, citing Kostolányi–Mišún 2018, Theorem 7.1), we prove directly that any non-locally-finite commutative semiring contains an element `a` with all powers `a^n` distinct, and rule out `Rec(K) = Rec_alt(K)` in both the characteristic-`0` case (via a Hankel determinant obstruction on `n ↦ 2^(n^2)`) and the finite-additive-period case (via localization `LocPow`, idempotent corner projection `IdemSub`, Grothendieck ring completion, and Vandermonde/binomial cancellation).
  - For Example 5.2 and Proposition 5.3 (`homLang2_not_recAlt`, citing Grabolle 2023, Proposition 5.3), we establish a complete Zero / Superlinear / Affine degree trichotomy for iterated polynomial systems over `BoolPoly` (`boolPoly_iter_trichotomy`, `boolPoly_eval_trichotomy`) via simultaneous max-plus / min-plus walk quasilinearity (`BoolPolyGrowth.lean`) and finish by a prime-avoidance argument.
  - For Proposition 6.3 (`recAlt_closed_ringHom`, citing Borchardt 2006, Lemma 3), we directly construct the pushforward WTA `WTA.mapRingHom` and prove `rec_closed_ringHom`.

## Verification

Verified with zero `sorry`s and standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe module-system Papers.arxiv_2608_24262
lake exe axioms --module Papers.arxiv_2608_24262
lake exe runLinter --no-build
```
