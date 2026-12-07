module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miryam Mi-Ying Huang, Chung-Wei Lee, Max
   Raffel, Er-Cheng Tang, "Attribute-based Undetectable Watermarking for Generative AI Models",
   arXiv:2608.03174v1, https://arxiv.org/abs/2608.03174. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03174.Construction
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Lemma 15: Consistency of Construction 1

Formalizes Lemma 15 (`lemma:consistency`, `main.tex:781–788`) of Huang–Lee–Raffel–Tang
(`arXiv:2608.03174v1`): Construction 1 satisfies consistency (`def:consistency`) assuming only
correctness of the underlying constrained PRF.

## Main results

* `Papers.arxiv_2608_03174.lemma_consistency`: Construction 1 satisfies consistency whenever
  the underlying CPRF satisfies correctness (`CPRFdef`, `main.tex:755–758`).
-/

public section

namespace Papers.arxiv_2608_03174

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-- **Lemma 15 (`lemma:consistency`, `main.tex:781–788`)**:
Construction 1 (`abWatermarkScheme K`) satisfies consistency (`def:consistency`,
`main.tex:523–534`) whenever the underlying constrained PRF `K.cprf` satisfies correctness. -/
theorem lemma_consistency {Sym : Type} [DecidableEq Sym] {encSym : Sym ↪ List Bool}
    (K : ConstructionComponents encSym) (hCorrect : K.cprf.IsCorrect) :
    (abWatermarkScheme K).IsConsistent K.classifier K.cprf.validPolicy K.cprf.evalPolicy := by
  intro f out hfValid hAuth
  let x : ℕ → List Bool := fun κ => K.classifier.classify κ (out κ)
  have hxLen : ∀ κ, (x κ).length = K.cprf.inLen κ := fun κ => by
    rw [K.classifier.classify_length, K.attrLen_eq]
  have hneg := hCorrect f x hfValid hxLen hAuth
  refine negligible_of_le hneg fun κ => ?_
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal,
    ABWatermarkingScheme.eval_consistencyFailGame, ConstrainedPRF.eval_correctnessFailGame,
    ConstructionComponents.toScheme_setup, ConstructionComponents.toScheme_issue,
    ConstructionComponents.toScheme_detect, ConstructionComponents.toScheme_masterDetect]
  simp only [PMF.map, Function.comp_def, PMF.bind_apply, PMF.pure_apply]
  refine tsum_le_tsum fun msk => mul_le_mul_right (tsum_le_tsum fun dk =>
    mul_le_mul_right ?_ _) _
  by_cases heq : K.cprf.eval κ msk (x κ) = K.cprf.ceval κ dk (x κ)
  · have hdet : K.detect κ dk (out κ) = K.masterDetect κ msk (out κ) := by
      rw [ConstructionComponents.detect_eq_prc_decode,
        ConstructionComponents.masterDetect_eq_prc_decode]
      dsimp only [x] at heq
      rw [heq]
    simp [hdet]
  · have htrue : decide (K.cprf.eval κ msk (x κ) ≠ K.cprf.ceval κ dk (x κ)) = true :=
      decide_eq_true heq
    rw [htrue]
    simp only [↓reduceIte]
    split_ifs <;> simp

end Papers.arxiv_2608_03174
