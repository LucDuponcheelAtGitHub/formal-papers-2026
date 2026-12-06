module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Levit, "No regular icosahedron has
   a rational point on every face: a proof checked in Lean", arXiv:2611.11577 (v1),
   https://arxiv.org/abs/2611.11577v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11577.KCheck
public import Papers.arxiv_2611_11577.CertR0
public import Papers.arxiv_2611_11577.CertR1
public import Papers.arxiv_2611_11577.CertR2
public import Papers.arxiv_2611_11577.CertR3
public import Papers.arxiv_2611_11577.CertR4
public import Papers.arxiv_2611_11577.CertR5
public import Papers.arxiv_2611_11577.CertC00
public import Papers.arxiv_2611_11577.CertC01
public import Papers.arxiv_2611_11577.CertC02
public import Papers.arxiv_2611_11577.CertC03
public import Papers.arxiv_2611_11577.CertC04
public import Papers.arxiv_2611_11577.CertC05
public import Papers.arxiv_2611_11577.CertC06
public import Papers.arxiv_2611_11577.CertC07
public import Papers.arxiv_2611_11577.CertC08
public import Papers.arxiv_2611_11577.CertC09
public import Papers.arxiv_2611_11577.CertC10
public import Papers.arxiv_2611_11577.CertC11
public import Papers.arxiv_2611_11577.CertC12
public import Papers.arxiv_2611_11577.CertC13
public import Papers.arxiv_2611_11577.CertC14
public import Papers.arxiv_2611_11577.CertC15
public import Papers.arxiv_2611_11577.CertC16
public import Papers.arxiv_2611_11577.CertC17
public import Papers.arxiv_2611_11577.CertC18
public import Papers.arxiv_2611_11577.CertC19
public import Papers.arxiv_2611_11577.CertC20
public import Papers.arxiv_2611_11577.CertC21
public import Papers.arxiv_2611_11577.CertC22
public import Papers.arxiv_2611_11577.CertC23
public import Papers.arxiv_2611_11577.CertC24
public import Papers.arxiv_2611_11577.CertC25
public import Papers.arxiv_2611_11577.CertC26
public import Papers.arxiv_2611_11577.CertC27
public import Papers.arxiv_2611_11577.CertC28
public import Papers.arxiv_2611_11577.CertC29
public import Papers.arxiv_2611_11577.CertC30
public import Papers.arxiv_2611_11577.CertC31
public import Papers.arxiv_2611_11577.CertC32
public import Papers.arxiv_2611_11577.CertC33
public import Papers.arxiv_2611_11577.CertC34
public import Papers.arxiv_2611_11577.CertC35
import Mathlib.Tactic

/-!
# Collection of All 48 Separation Certificates

Aggregates the 12 kernel-verified real-case certificate trees `CertR0`..`CertR5` and the 36
kernel-verified complex-case certificate trees `CertC00`..`CertC35` into indexed functions
`certTreeR` and `certTreeC` together with `certTreeR_valid` and `certTreeC_valid`.

## Main declarations

- `Papers.arxiv_2611_11577.certTreeR`, `certTreeR_valid`: indexed real-case certificates.
- `Papers.arxiv_2611_11577.certTreeC`, `certTreeC_valid`: indexed complex-case certificates.

## Source correspondence

- `icosahedron-rational-faces-en.tex`, Sections 4.3–4.4 and
  Table 2 (`arXiv:2611.11577v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2611_11577

/-- The kernel-verified real-case certificate tree for chart `c : Fin 6` and sign `sig : Bool`. -/
def certTreeR (c : Fin 6) (sig : Bool) : CertTreeR :=
  match c, sig with
  | 0, true  => certTreeR_0_p
  | 0, false => certTreeR_0_m
  | 1, true  => certTreeR_1_p
  | 1, false => certTreeR_1_m
  | 2, true  => certTreeR_2_p
  | 2, false => certTreeR_2_m
  | 3, true  => certTreeR_3_p
  | 3, false => certTreeR_3_m
  | 4, true  => certTreeR_4_p
  | 4, false => certTreeR_4_m
  | 5, true  => certTreeR_5_p
  | 5, false => certTreeR_5_m

/-- Every real-case certificate tree passes `checkTreeR` at the root cell. -/
theorem certTreeR_valid (c : Fin 6) (sig : Bool) :
    checkTreeR c.val sig 0 0 0 0 0 (certTreeR c sig) = true := by
  fin_cases c <;> cases sig
  · exact certR_0_m_valid
  · exact certR_0_p_valid
  · exact certR_1_m_valid
  · exact certR_1_p_valid
  · exact certR_2_m_valid
  · exact certR_2_p_valid
  · exact certR_3_m_valid
  · exact certR_3_p_valid
  · exact certR_4_m_valid
  · exact certR_4_p_valid
  · exact certR_5_m_valid
  · exact certR_5_p_valid

/-- The kernel-verified complex-case certificate tree for chart pair `(c₁, c₂)`. -/
def certTreeC (c1 c2 : Fin 6) : CertTreeC :=
  match c1, c2 with
  | 0, 0 => certTreeC_0_0
  | 0, 1 => certTreeC_0_1
  | 0, 2 => certTreeC_0_2
  | 0, 3 => certTreeC_0_3
  | 0, 4 => certTreeC_0_4
  | 0, 5 => certTreeC_0_5
  | 1, 0 => certTreeC_1_0
  | 1, 1 => certTreeC_1_1
  | 1, 2 => certTreeC_1_2
  | 1, 3 => certTreeC_1_3
  | 1, 4 => certTreeC_1_4
  | 1, 5 => certTreeC_1_5
  | 2, 0 => certTreeC_2_0
  | 2, 1 => certTreeC_2_1
  | 2, 2 => certTreeC_2_2
  | 2, 3 => certTreeC_2_3
  | 2, 4 => certTreeC_2_4
  | 2, 5 => certTreeC_2_5
  | 3, 0 => certTreeC_3_0
  | 3, 1 => certTreeC_3_1
  | 3, 2 => certTreeC_3_2
  | 3, 3 => certTreeC_3_3
  | 3, 4 => certTreeC_3_4
  | 3, 5 => certTreeC_3_5
  | 4, 0 => certTreeC_4_0
  | 4, 1 => certTreeC_4_1
  | 4, 2 => certTreeC_4_2
  | 4, 3 => certTreeC_4_3
  | 4, 4 => certTreeC_4_4
  | 4, 5 => certTreeC_4_5
  | 5, 0 => certTreeC_5_0
  | 5, 1 => certTreeC_5_1
  | 5, 2 => certTreeC_5_2
  | 5, 3 => certTreeC_5_3
  | 5, 4 => certTreeC_5_4
  | 5, 5 => certTreeC_5_5

/-- Every complex-case certificate tree passes `checkTreeC` at the root cell. -/
theorem certTreeC_valid (c1 c2 : Fin 6) :
    checkTreeC c1.val c2.val 0 0 0 0 0 0 (certTreeC c1 c2) = true := by
  fin_cases c1 <;> fin_cases c2
  · exact certC_0_0_valid
  · exact certC_0_1_valid
  · exact certC_0_2_valid
  · exact certC_0_3_valid
  · exact certC_0_4_valid
  · exact certC_0_5_valid
  · exact certC_1_0_valid
  · exact certC_1_1_valid
  · exact certC_1_2_valid
  · exact certC_1_3_valid
  · exact certC_1_4_valid
  · exact certC_1_5_valid
  · exact certC_2_0_valid
  · exact certC_2_1_valid
  · exact certC_2_2_valid
  · exact certC_2_3_valid
  · exact certC_2_4_valid
  · exact certC_2_5_valid
  · exact certC_3_0_valid
  · exact certC_3_1_valid
  · exact certC_3_2_valid
  · exact certC_3_3_valid
  · exact certC_3_4_valid
  · exact certC_3_5_valid
  · exact certC_4_0_valid
  · exact certC_4_1_valid
  · exact certC_4_2_valid
  · exact certC_4_3_valid
  · exact certC_4_4_valid
  · exact certC_4_5_valid
  · exact certC_5_0_valid
  · exact certC_5_1_valid
  · exact certC_5_2_valid
  · exact certC_5_3_valid
  · exact certC_5_4_valid
  · exact certC_5_5_valid

end Papers.arxiv_2611_11577
