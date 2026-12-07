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

public import Papers.arxiv_2608_03174.AdaptiveRobustness
public import Papers.arxiv_2608_03174.Consistency
public import Papers.arxiv_2608_03174.Soundness
public import Papers.arxiv_2608_03174.Undetectability

/-!
# Theorem 12: Main Security Theorem for Construction 1

Formalizes Theorem 12 (`thm:main-theorem`, `main.tex:690–692`) of Huang–Lee–Raffel–Tang
(`arXiv:2608.03174v1`), combining Lemmas 15–18:

* Consistency (`lemma_consistency`, Lemma 15),
* Adaptive robustness (`lemma_adaptive_robustness` and `lemma_adaptive_robustness_full`, Lemma 16),
* Attribute-based undetectability (`lemma_undetectability`, Lemma 17), and
* Soundness (`lemma_soundness`, Lemma 18).

## Main results

* `Papers.arxiv_2608_03174.thm_main_theorem`: Construction 1 satisfies consistency,
  unauthorized-generation adaptive robustness (`main.tex:546`), attribute-based undetectability,
  and soundness using only the paper's primitives.
* `Papers.arxiv_2608_03174.thm_main_theorem_full`: Construction 1 satisfies consistency,
  literal Definition 9 adaptive robustness (`main.tex:548–566`), attribute-based undetectability,
  and soundness assuming additionally `K.NoAuthorizedFlip δ`.
-/

public section

namespace Papers.arxiv_2608_03174

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-- **Theorem 12 (`thm:main-theorem`, `main.tex:690–692`)**: Construction 1 (`abWatermarkScheme K`)
is an attribute-based watermarking scheme satisfying consistency (`def:consistency`),
unauthorized-generation adaptive robustness against `δ`-fraction corruptions (`main.tex:546`),
attribute-based undetectability (`def:abundetectability`), and soundness (`def:soundness`). -/
theorem thm_main_theorem {Sym : Type} [DecidableEq Sym] {encSym : Sym ↪ List Bool}
    (K : ConstructionComponents encSym)
    (hCorrect : K.cprf.IsCorrect)
    (hAdapt : K.cprf.IsAdaptiveSecure)
    (hPRG : PRG K.prg K.prgLen)
    (hOutMono : StrictMono K.cprf.outLen)
    (hPRCPseudo : K.prc.IsPseudorandom)
    (hPRCSound : K.prc.IsSound)
    {δ : ℚ} (hδ : 0 < δ)
    (hPRCRobust : K.prc.IsAdaptiveRobust (2 * δ))
    (hRec : K.model.AdmitsRandRecovery K.randRecover δ)
    {η : ℕ → ℝ≥0} (hCons : K.classifier.IsConsistent K.model η)
    (hConsNeg : Negligible fun κ => 1 - η κ)
    {ε_adv : ℕ → ℝ≥0} (hAdvRob : K.classifier.IsAdaptiveAdversariallyRobust K.model δ ε_adv)
    (hAdvNeg : Negligible ε_adv) :
    (abWatermarkScheme K).IsConsistent K.classifier K.cprf.validPolicy K.cprf.evalPolicy ∧
    K.IsUnauthAdaptiveRobust δ ∧
    (abWatermarkScheme K).IsUndetectable K.model K.classifier
      K.cprf.validPolicy K.cprf.evalPolicy ∧
    (abWatermarkScheme K).IsSound K.classifier K.cprf.validPolicy K.cprf.evalPolicy :=
  ⟨lemma_consistency K hCorrect,
    lemma_adaptive_robustness K hAdapt hPRG hOutMono hPRCPseudo hδ hPRCRobust hRec
      hCons hConsNeg hAdvRob hAdvNeg,
    lemma_undetectability K hAdapt hPRG hOutMono hPRCPseudo hCons hConsNeg,
    lemma_soundness K hAdapt hPRG hOutMono hPRCSound⟩

/-- **Theorem 12 (literal Definition 9 full adaptive robustness form, `main.tex:690–692`)**:
Construction 1 satisfies consistency, literal `ABWatermarkingScheme.IsFullAdaptiveRobust`
(`main.tex:548–566`), attribute-based undetectability, and soundness when additionally assuming
`K.NoAuthorizedFlip δ` (ruling out authorized-to-unauthorized perturbations via `dk_f`; see
`CounterexampleRobustness` and `README.md` `## Formalization Notes`). -/
theorem thm_main_theorem_full {Sym : Type} [DecidableEq Sym] {encSym : Sym ↪ List Bool}
    (K : ConstructionComponents encSym)
    (hCorrect : K.cprf.IsCorrect)
    (hAdapt : K.cprf.IsAdaptiveSecure)
    (hPRG : PRG K.prg K.prgLen)
    (hOutMono : StrictMono K.cprf.outLen)
    (hPRCPseudo : K.prc.IsPseudorandom)
    (hPRCSound : K.prc.IsSound)
    {δ : ℚ} (hδ : 0 < δ)
    (hPRCRobust : K.prc.IsAdaptiveRobust (2 * δ))
    (hRec : K.model.AdmitsRandRecovery K.randRecover δ)
    {η : ℕ → ℝ≥0} (hCons : K.classifier.IsConsistent K.model η)
    (hConsNeg : Negligible fun κ => 1 - η κ)
    {ε_adv : ℕ → ℝ≥0} (hAdvRob : K.classifier.IsAdaptiveAdversariallyRobust K.model δ ε_adv)
    (hAdvNeg : Negligible ε_adv)
    (hNoAuthFlip : K.NoAuthorizedFlip δ) :
    (abWatermarkScheme K).IsConsistent K.classifier K.cprf.validPolicy K.cprf.evalPolicy ∧
    (abWatermarkScheme K).IsFullAdaptiveRobust K.classifier
      K.cprf.validPolicy K.cprf.evalPolicy δ ∧
    (abWatermarkScheme K).IsUndetectable K.model K.classifier
      K.cprf.validPolicy K.cprf.evalPolicy ∧
    (abWatermarkScheme K).IsSound K.classifier K.cprf.validPolicy K.cprf.evalPolicy :=
  ⟨lemma_consistency K hCorrect,
    lemma_adaptive_robustness_full K hAdapt hPRG hOutMono hPRCPseudo hδ hPRCRobust hRec
      hCons hConsNeg hAdvRob hAdvNeg hNoAuthFlip,
    lemma_undetectability K hAdapt hPRG hOutMono hPRCPseudo hCons hConsNeg,
    lemma_soundness K hAdapt hPRG hOutMono hPRCSound⟩

end Papers.arxiv_2608_03174
