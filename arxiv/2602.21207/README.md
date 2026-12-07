# Three-Sign Cancellation Hypernumber Systems and Associator Curvature (`arXiv:2602.21207v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jaehwan Kim, *Three-sign cancellation hypernumber systems and associator curvature* (`arXiv:2602.21207v1`).

## Source & Attribution

- **Title:** Three-sign cancellation hypernumber systems and associator curvature
- **Author:** Jaehwan Kim
- **Copyright:** Copyright © 2026 Jaehwan Kim (retained by the author under the license below)
- **Source:** [arXiv:2602.21207](https://arxiv.org/abs/2602.21207) (formalized version: `arXiv:2602.21207v1`, source file `main_submission_v2.tex`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties:** The source work and this formalization are provided without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice:** This Lean 4 formalization (including all `.lean` modules under `Papers/arxiv-2602.21207/`, `Papers/arxiv-2602.21207.lean`, `README.md`, and `formalization.yaml`) is an AI-generated mathematical translation and formalization adapted from the source preprint. No endorsement by, or affiliation with, the original author is implied.

## Scope

All formalizable definitions, lemmas, propositions, theorems, corollaries, and examples in Sections 1–6 of `arXiv:2602.21207v1` are formalized in Lean 4 with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

Three minor source discrepancies in `arXiv:2602.21207v1` (Lemma 4.2 on permutation invariance of associativity at a triple, the proof-text equality remark in Corollary 3.29, and the zero-branch condition in Lemma 6.15 (3)) are documented with compiling Lean counterexample witnesses and sharp repairs under [`## Formalization Notes`](#formalization-notes).

## Module Map

| Paper Section | Lean Module | Main Declarations |
| :--- | :--- | :--- |
| Shared Definitions | `Papers.arxiv_2602_21207.Defs` | `NonzeroSign`, `Sign4`, `cancellationMass`, `IsAssocAt`, `IsHyperring`, `IsHyperfield`, `LeftHypersemimodule`, `IsLaxHypermagmaHom`, `IsSignEnvelope`, `Hypernumber`, `posSector`, `negSector`, `lambdaSector`, `iemb`, `Rc`, `CancellationMonoid`, `IsAmbientRep` |
| Sec. 2 (`sec:prelim`) & Sec. 6.1 (`C`) | `Papers.arxiv_2602_21207.Preliminaries` | `cancellationMass_cocycle`, `IsAssocAt.rev_iff`, `SignHyperfield.isHyperfield`, `SignHyperfield.toSign4`, `realSign`, `realSign_add_mem`, `realSignInclHom` |
| Sec. 3.1–3.2 (`subsec:universe-embedding`, `subsec:multiplicative`) | `Papers.arxiv_2602_21207.ThreeSignMul` | `Hypernumber.ext_sgn_mag`, `iemb_injective`, `Rc_eq_union`, `Hypernumber.instCommMonoidWithZero`, `Hypernumber.ofPos_unit_inv`, `Hypernumber.ofNeg_unit_inv`, `unitsEquivRealUnits`, `isIdempotentElem_iff` |
| Sec. 3.3–3.4 (`subsec:hyperaddition`, `subsec:scalar`) | `Papers.arxiv_2602_21207.ThreeSignAdd` | `Hypernumber.instHyperAdd`, `Hypernumber.instInvolutiveNeg`, `Rc.instField`, `realRingEquivRc`, `smul_hadd`, `Hypernumber.instLeftHypersemimoduleNNReal`, `cor_H_Rge0_hypersemimodule`, `not_add_smul_singleton_of_lambda` |
| Sec. 4 (`sec:assoc`) & Sec. 1 (`thm:intro-defect`) | `Papers.arxiv_2602_21207.Associativity` | `isAssocAt_rev_iff`, `assoc_not_permutation_invariant`, `isAssocAt_of_zero`, `isAssocAt_of_mem_Rc`, `realAddEquivRc`, `not_isAssoc_hypernumber`, `not_isReversibleHyperop_hypernumber`, `not_exists_reversible_neg_hypernumber`, `assoc_bracketings_pos_neg_lambda`, `not_isAssocAt_pos_neg_lambda`, `isAssocAt_pos_lambda_neg`, `isAssocAt_neg_lambda_pos`, `leftMag`, `rightMag`, `assocCurv`, `continuous_assocCurv`, `assocCurv_smul`, `thm_intro_defect`, `thm_defect_summary` |
| Sec. 5 (`sec:sign-envelope`) | `Papers.arxiv_2602_21207.SignEnvelope` | `Sign4.instHyperAdd`, `Sign4.instAddCanonicalHypergroup`, `SignHyperfield.toSign4Hom`, `signImage`, `signImage_subset_hadd_sgn`, `reachableSigns`, `reachableSigns_eq_hadd`, `iUnion_signImage_eq_hadd`, `sgn_isLaxHypermagmaHom`, `sgn_isSignEnvelope` |
| Sec. 6.1 (`subsec:ambient-monoid`) | `Papers.arxiv_2602_21207.CancellationMonoid` | `CancellationMonoid.instAddCommMonoid`, `CancellationMonoid.equivRealProdNNReal`, `CancellationMonoid.proj`, `CancellationMonoid.proj_surjective`, `CancellationMonoid.mker_proj` |
| Sec. 6.2–6.3 (`subsec:ambient-link-H`, `subsec:ambient-nogo`) | `Papers.arxiv_2602_21207.AmbientRepresentation` | `Hypernumber.realShadow`, `Hypernumber.cancelCoord`, `ambientEmb`, `ambientEmb_injective`, `ambient_sum_triple`, `projLambda`, `projLambda_smul_nonneg_cases`, `not_projLambda_smul_conj_at_zero_scalar`, `not_projLambda_smul_conj_at_zero_state`, `ambient_two_bracketings`, `thm_ambient_defect_summary`, `isAmbientRep_discreteHyper_real`, `IsAmbientRep.bracket_intersection_nonempty`, `no_ambient_representation`, `not_exists_ambient_representation` |
| Umbrella | `Papers.arxiv_2602_21207` | Re-exports all eight section modules |

## Formalization Notes

Three localized discrepancies in `main_submission_v2.tex` (`arXiv:2602.21207v1`) were identified and resolved with standard-Lean-axiom witnesses and sharp repairs:

1. **Permutation invariance of triple associativity (Lemma 4.2, `main_submission_v2.tex:2181-2208`, `arXiv:2602.21207v1`):**
   - *Observation:* Lemma 4.2 states that if `⊞` on `H` is associative at `(x, y, z)`, then it is associative at every permutation `(x', y', z')` of `(x, y, z)`. In the proof (line 2198), commutativity is invoked to assert `y ⊞ (x ⊞ z) = x ⊞ (y ⊞ z)`, which does not hold in general for a commutative hypermagma.
   - *Counterexample & Lean witness:* Taking `x = (+, 1)`, `y = (Λ, 1)`, and `z = (-, 1)` in `H` yields `(x ⊞ y) ⊞ z = {(Λ, 3)} = x ⊞ (y ⊞ z)`, whereas `(x ⊞ z) ⊞ y = {(Λ, 1)} ≠ {(Λ, 3)} = x ⊞ (z ⊞ y)` (as also noted in Remark 4.12). In `Papers/arxiv-2602.21207/Associativity.lean`, `Papers.arxiv_2602_21207.assoc_not_permutation_invariant` proves `IsAssocAt (+, 1) (Λ, 1) (-, 1) ∧ ¬IsAssocAt (+, 1) (-, 1) (Λ, 1)`, and `Papers.arxiv_2602_21207.not_isAssocAt_perm_of_isAssocAt` proves `¬∀ x y z : Hypernumber, IsAssocAt x y z → IsAssocAt x z y`.
   - *Sharp repair & dependents:* Under commutativity, triple associativity is invariant under reversal `(x, y, z) ↦ (z, y, x)` (`Papers.arxiv_2602_21207.IsAssocAt.rev_iff` in `Preliminaries.lean` and `Papers.arxiv_2602_21207.isAssocAt_rev_iff` in `Associativity.lean`). All downstream results (Lemma 4.3 via `Papers.arxiv_2602_21207.isAssocAt_of_zero` and Remark 4.6 via `Papers.arxiv_2602_21207.isAssocAt_of_mem_Rc`) are proved unconditionally by verifying all three positions directly.

2. **Proof-text equality remark in scalar sub-distributivity (Corollary 3.29, `main_submission_v2.tex:2108-2112`, `arXiv:2602.21207v1`):**
   - *Observation:* The statement of Corollary 3.29 requires only the inclusion `(s₁ + s₂) · x ⊆ (s₁ · x) ⊞ (s₂ · x)` for `s₁, s₂ ≥ 0` and `x ∈ H`, which holds everywhere. However, the proof text (lines 2109–2110) states that this inclusion *"holds with equality"*, which fails on the `Λ`-sector.
   - *Counterexample & Lean witness:* For `s₁ = s₂ = 1 ∈ ℝ≥0` and `x = (Λ, 1) ∈ H`, `{(1 + 1) · (Λ, 1)} = {(Λ, 2)}` whereas `(Λ, 1) ⊞ (Λ, 1) = {(Λ, 2), 0}`. `Papers.arxiv_2602_21207.Hypernumber.instLeftHypersemimoduleNNReal` proves the corollary statement faithfully, and `Papers.arxiv_2602_21207.not_add_smul_singleton_of_lambda` witnesses the failure of singleton equality in `Papers/arxiv-2602.21207/ThreeSignAdd.lean`.

3. **Zero-branch condition in scalar homogeneity of $P_\Lambda$ (Lemma 6.15 (3), `main_submission_v2.tex:4562-4590`, `arXiv:2602.21207v1`):**
   - *Observation:* Item (3) states that for `λ ≥ 0` and `(x, c) ∈ K`, `P_Λ(λ x, λ c)` equals `0` when `λ = 0, (x, c) = (0, 0)` (conjunction, following the `\begin{cases}` convention in Lemma 3.25 and Definition 6.14) and `(Λ, λ(|x| + c))` otherwise. When `λ = 0` with `(x, c) ≠ (0, 0)`, or `λ > 0` with `(x, c) = (0, 0)`, the conjunction fails so the second branch yields invalid magnitude `0` while `P_Λ(λ x, λ c) = P_Λ(0, 0) = 0`; the proof (lines 4583–4585) skips `(λ > 0, (x, c) = (0, 0))`.
   - *Counterexamples & Lean witnesses:* Both `(0, (1, 0))` and `(1, (0, 0))` refute the conjunction branch, witnessed by `Papers.arxiv_2602_21207.not_projLambda_smul_conj_at_zero_scalar` and `Papers.arxiv_2602_21207.not_projLambda_smul_conj_at_zero_state` in `Papers/arxiv-2602.21207/AmbientRepresentation.lean`.
   - *Sharp repair:* Replace the zero-branch conjunction with the disjunction `λ = 0 ∨ (x, c) = (0, 0)`, proved in `Papers.arxiv_2602_21207.projLambda_smul_nonneg_cases` (together with `Papers.arxiv_2602_21207.projLambda_smul_nonneg` and `Papers.arxiv_2602_21207.projLambda_smul_pos`).
