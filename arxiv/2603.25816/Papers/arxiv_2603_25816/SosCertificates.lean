module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayan Mazouz, Luca Laurenti, Morteza
   Lahijanian, "Time-Varying Reach-Avoid Control Certificates for Stochastic Systems",
   arXiv:2603.25816 (v1), https://arxiv.org/abs/2603.25816. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25816.Defs
public import Papers.arxiv_2603_25816.NonnegPolynomials
public import Papers.arxiv_2603_25816.ReachAvoidCertificates
public import Papers.arxiv_2603_25816.PolynomialDynamics
public import PaperLib.Optimization.SumOfSquares.GramMatrix

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Sum-of-Squares Reach-Avoid Certificates and Complexity

Formalizes Section 5.1 ("Certificate Synthesis via SOS Polynomials") and Section 5.1.1
("Computational Complexity") of Mazouz, Laurenti, and Lahijanian (`arXiv:2603.25816v1`) under
standard Lean axioms.

## Main declarations

* Time-varying SOS certificates (Theorem 6, Remark 4, and infinite-horizon extension):
  `IsTimeVaryingSOSCertOn`, `IsTimeVaryingSOSCert`, `IsTimeVaryingUnboundedSOSCert`,
  `reachAvoidProb_ge_of_isTimeVaryingSOSCertOn`, `verifiesReachAvoid_of_isTimeVaryingSOSCertOn`,
  `reachAvoidProb_ge_of_isTimeVaryingSOSCert`, `verifiesReachAvoid_of_isTimeVaryingSOSCert`,
  `reachAvoidProb_top_ge_of_isTimeVaryingUnboundedSOSCert_sdiff`,
  `reachAvoidProb_top_ge_of_isTimeVaryingUnboundedSOSCert_max`.
* Time-varying polynomial feedback controller SOS certificates (`π : X × ℕ → U`,
  Theorem 6 / Remark 4): `IsTimeVaryingPolicySOSCertOn`, `IsTimeVaryingPolicySOSCert`,
  `isTimeVaryingPolicyReachAvoidCertOn_of_isTimeVaryingPolicySOSCertOn`,
  `reachAvoidProb_ge_of_isTimeVaryingPolicySOSCertOn`,
  `verifiesTimeVaryingReachAvoid_of_isTimeVaryingPolicySOSCertOn`,
  `isTimeVaryingPolicyReachAvoidCert_of_isTimeVaryingPolicySOSCert`,
  `reachAvoidProb_ge_of_isTimeVaryingPolicySOSCert`,
  `verifiesTimeVaryingReachAvoid_of_isTimeVaryingPolicySOSCert`.
* Time-invariant SOS certificates (Corollary 7): `IsTimeInvariantSOSCertOn`,
  `IsTimeInvariantSOSCert`, `reachAvoidProb_natCast_ge_of_isTimeInvariantSOSCertOn`,
  `reachAvoidProb_top_ge_of_isTimeInvariantSOSCertOn_of_isCompact`,
  `verifiesReachAvoid_top_of_isTimeInvariantSOSCertOn_of_isCompact`,
  `reachAvoidProb_natCast_ge_of_isTimeInvariantSOSCert`,
  `reachAvoidProb_natCast_ge_of_isTimeInvariantSOSCert_of_stepZero`,
  `reachAvoidProb_top_ge_of_isTimeInvariantSOSCert_of_isCompact`,
  `verifiesReachAvoid_top_of_isTimeInvariantSOSCert_of_isCompact`.
* Computational complexity (Section 5.1.1): `monomialCount`,
  `card_boundedDegreeIndex_fin_eq_monomialCount`, `isBoundedDegreeSOS_iff_gramMatrix_of_size`,
  `symmGramVarCount_le_sq`, `timeVarying_sdp_complexity_ratio`.

## Source correspondence

* `arXiv:2603.25816v1`, `TAC/sections/2_problem.tex:12` and `TAC/sections/5_sos.tex`
  (Theorem 6, Remark 4, Corollary 7, lines 22–99):
  `IsTimeVaryingSOSCertOn`, `IsTimeVaryingSOSCert`, `IsTimeVaryingUnboundedSOSCert`,
  `IsTimeVaryingPolicySOSCertOn`, `IsTimeVaryingPolicySOSCert`,
  `IsTimeInvariantSOSCertOn`, `IsTimeInvariantSOSCert`, and their probability-bound and
  verification theorems.
* `arXiv:2603.25816v1`, `TAC/sections/5_sos.tex` (Section 5.1.1, lines 135–149):
  `monomialCount`, `card_boundedDegreeIndex_fin_eq_monomialCount`,
  `isBoundedDegreeSOS_iff_gramMatrix_of_size`, `symmGramVarCount_le_sq`,
  `timeVarying_sdp_complexity_ratio`.

## Formalization notes

In `TAC/sections/5_sos.tex:44, 89` (Eq. (18f) of Theorem 6 and Eq. (19e) of Corollary 7,
`arXiv:2603.25816v1`), the initial-set SOS constraint is written with `+ L₀(x)ᵀ h₀(x)` instead of
`- L₀(x)ᵀ h₀(x)` (refuted in `SosSynthesis.lean`, `counterexample_literal_sos_initial_sign`).
All repaired certificates here use `- sosDot L₀ h₀`, together with the non-exit / compactness
hypotheses inherited from Corollary 5 (`ReachAvoidCertificates.lean`).
-/

public section
namespace Papers.arxiv_2603_25816

open MeasureTheory ProbabilityTheory MvPolynomial Filter Set Optimization.SumOfSquares
open scoped ENNReal Topology

/-! ### Section 5.1: Time-varying SOS certificates (Theorem 6 & Remark 4) -/

section TimeVaryingSOS
variable {n m w lx lr lu ls l₀ : ℕ}
  (F : Fin n → MvPolynomial (Fin n ⊕ Fin m ⊕ Fin w) ℝ)
  (μw : Measure (Fin w → ℝ)) (P : Fin m → MvPolynomial (Fin n) ℝ)

/-- Domain-restricted time-varying bounded-horizon SOS reach-avoid certificate (Remark 4),
enforcing `R i - L_X^i · h_X ∈ Λ` on `basicClosedSet (Set.range hX)` and repaired initial
constraint `R H - C γ - L₀ · h₀ ∈ Λ`. -/
@[nolint defsWithUnderscore]
def IsTimeVaryingSOSCertOn (hX : Fin lx → MvPolynomial (Fin n) ℝ)
    (hr : Fin lr → MvPolynomial (Fin n) ℝ) (hu : Fin lu → MvPolynomial (Fin n) ℝ)
    (hsbar : Fin ls → MvPolynomial (Fin n) ℝ) (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ)
    (H : ℕ) (R : ℕ → MvPolynomial (Fin n) ℝ) (α β : ℕ → ℝ) (γ : ℝ) : Prop :=
  (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
  (∀ i ≤ H, ∃ LX : Fin lx → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (LX j)) ∧ IsSumSq (R i - sosDot LX hX)) ∧
  (∀ i ≤ H, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
  (∀ i ≤ H, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
  (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
  (∀ i ∈ Finset.Icc 1 H, ∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Ls j)) ∧ IsSumSq (-R i + polyNextExpectation F P μw (R (i - 1)) -
      C (α (i - 1)) + C (α i) + C (β i) - sosDot Ls hsbar)) ∧
  (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R H - C γ - sosDot L₀ h₀))

theorem isTimeVaryingSOSCertOn_def : IsTimeVaryingSOSCertOn F μw P =
    fun (hX : Fin lx → MvPolynomial (Fin n) ℝ) (hr : Fin lr → MvPolynomial (Fin n) ℝ)
      (hu : Fin lu → MvPolynomial (Fin n) ℝ) (hsbar : Fin ls → MvPolynomial (Fin n) ℝ)
      (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ) H R α β γ ↦
    (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
    (∀ i ≤ H, ∃ LX : Fin lx → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (LX j)) ∧ IsSumSq (R i - sosDot LX hX)) ∧
    (∀ i ≤ H, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
    (∀ i ≤ H, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
    (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
    (∀ i ∈ Finset.Icc 1 H, ∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Ls j)) ∧ IsSumSq (-R i + polyNextExpectation F P μw (R (i - 1)) -
        C (α (i - 1)) + C (α i) + C (β i) - sosDot Ls hsbar)) ∧
    (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R H - C γ - sosDot L₀ h₀)) := by rfl

@[simp, grind =] theorem isTimeVaryingSOSCertOn_iff
    {hX : Fin lx → MvPolynomial (Fin n) ℝ} {hr : Fin lr → MvPolynomial (Fin n) ℝ}
    {hu : Fin lu → MvPolynomial (Fin n) ℝ} {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ} {H : ℕ} {R : ℕ → MvPolynomial (Fin n) ℝ}
    {α β : ℕ → ℝ} {γ : ℝ} :
    IsTimeVaryingSOSCertOn F μw P hX hr hu hsbar h₀ H R α β γ ↔
      (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
      (∀ i ≤ H, ∃ LX : Fin lx → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (LX j)) ∧ IsSumSq (R i - sosDot LX hX)) ∧
      (∀ i ≤ H, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
      (∀ i ≤ H, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
      (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
      (∀ i ∈ Finset.Icc 1 H, ∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Ls j)) ∧ IsSumSq (-R i + polyNextExpectation F P μw (R (i - 1)) -
          C (α (i - 1)) + C (α i) + C (β i) - sosDot Ls hsbar)) ∧
      (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R H - C γ - sosDot L₀ h₀)) := by rfl

/-- Global time-varying bounded-horizon SOS reach-avoid certificate (repaired Theorem 6),
enforcing `R i ∈ Λ` globally and repaired initial constraint
`R H - C γ - L₀ · h₀ ∈ Λ`. -/
@[nolint defsWithUnderscore]
def IsTimeVaryingSOSCert (hr : Fin lr → MvPolynomial (Fin n) ℝ)
    (hu : Fin lu → MvPolynomial (Fin n) ℝ) (hsbar : Fin ls → MvPolynomial (Fin n) ℝ)
    (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ)
    (H : ℕ) (R : ℕ → MvPolynomial (Fin n) ℝ) (α β : ℕ → ℝ) (γ : ℝ) : Prop :=
  (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
  (∀ i ≤ H, IsSumSq (R i)) ∧
  (∀ i ≤ H, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
  (∀ i ≤ H, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
  (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
  (∀ i ∈ Finset.Icc 1 H, ∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Ls j)) ∧ IsSumSq (-R i + polyNextExpectation F P μw (R (i - 1)) -
      C (α (i - 1)) + C (α i) + C (β i) - sosDot Ls hsbar)) ∧
  (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R H - C γ - sosDot L₀ h₀))

theorem isTimeVaryingSOSCert_def : IsTimeVaryingSOSCert F μw P =
    fun (hr : Fin lr → MvPolynomial (Fin n) ℝ) (hu : Fin lu → MvPolynomial (Fin n) ℝ)
      (hsbar : Fin ls → MvPolynomial (Fin n) ℝ) (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ)
      H R α β γ ↦
    (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
    (∀ i ≤ H, IsSumSq (R i)) ∧
    (∀ i ≤ H, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
    (∀ i ≤ H, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
    (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
    (∀ i ∈ Finset.Icc 1 H, ∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Ls j)) ∧ IsSumSq (-R i + polyNextExpectation F P μw (R (i - 1)) -
        C (α (i - 1)) + C (α i) + C (β i) - sosDot Ls hsbar)) ∧
    (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R H - C γ - sosDot L₀ h₀)) := by rfl

@[simp, grind =] theorem isTimeVaryingSOSCert_iff
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {H : ℕ} {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ} :
    IsTimeVaryingSOSCert F μw P hr hu hsbar h₀ H R α β γ ↔
      (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
      (∀ i ≤ H, IsSumSq (R i)) ∧
      (∀ i ≤ H, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
      (∀ i ≤ H, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
      (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
      (∀ i ∈ Finset.Icc 1 H, ∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Ls j)) ∧ IsSumSq (-R i + polyNextExpectation F P μw (R (i - 1)) -
          C (α (i - 1)) + C (α i) + C (β i) - sosDot Ls hsbar)) ∧
      (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R H - C γ - sosDot L₀ h₀)) := by rfl

/-- Time-varying unbounded-horizon SOS reach-avoid certificate stabilizing at step `k + 1`
(infinite-horizon extension of Theorem 6 in `TAC/sections/5_sos.tex:98`). -/
@[nolint defsWithUnderscore]
def IsTimeVaryingUnboundedSOSCert (hr : Fin lr → MvPolynomial (Fin n) ℝ)
    (hu : Fin lu → MvPolynomial (Fin n) ℝ) (hsbar : Fin ls → MvPolynomial (Fin n) ℝ)
    (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ)
    (k : ℕ) (R : ℕ → MvPolynomial (Fin n) ℝ) (α β : ℕ → ℝ) (γ : ℝ) : Prop :=
  (0 ≤ γ ∧ (∀ i ≤ k + 1, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 k, 0 ≤ β i) ∧
  (∀ i ≤ k + 1, IsSumSq (R i)) ∧
  (∀ i ≤ k + 1, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
  (∀ i ≤ k + 1, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
  (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
  (∀ i ∈ Finset.Icc 1 k, ∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Ls j)) ∧ IsSumSq (-R i + polyNextExpectation F P μw (R (i - 1)) -
      C (α (i - 1)) + C (α i) + C (β i) - sosDot Ls hsbar)) ∧
  (∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Ls j)) ∧
      IsSumSq (-R (k + 1) + polyNextExpectation F P μw (R k) - sosDot Ls hsbar)) ∧
  (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R (k + 1) - C γ - sosDot L₀ h₀))

theorem isTimeVaryingUnboundedSOSCert_def : IsTimeVaryingUnboundedSOSCert F μw P =
    fun (hr : Fin lr → MvPolynomial (Fin n) ℝ) (hu : Fin lu → MvPolynomial (Fin n) ℝ)
      (hsbar : Fin ls → MvPolynomial (Fin n) ℝ) (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ)
      k R α β γ ↦
    (0 ≤ γ ∧ (∀ i ≤ k + 1, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 k, 0 ≤ β i) ∧
    (∀ i ≤ k + 1, IsSumSq (R i)) ∧
    (∀ i ≤ k + 1, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
    (∀ i ≤ k + 1, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
    (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
    (∀ i ∈ Finset.Icc 1 k, ∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Ls j)) ∧ IsSumSq (-R i + polyNextExpectation F P μw (R (i - 1)) -
        C (α (i - 1)) + C (α i) + C (β i) - sosDot Ls hsbar)) ∧
    (∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Ls j)) ∧
        IsSumSq (-R (k + 1) + polyNextExpectation F P μw (R k) - sosDot Ls hsbar)) ∧
    (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R (k + 1) - C γ - sosDot L₀ h₀)) := by rfl

@[simp, grind =] theorem isTimeVaryingUnboundedSOSCert_iff
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {k : ℕ} {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ} :
    IsTimeVaryingUnboundedSOSCert F μw P hr hu hsbar h₀ k R α β γ ↔
      (0 ≤ γ ∧ (∀ i ≤ k + 1, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 k, 0 ≤ β i) ∧
      (∀ i ≤ k + 1, IsSumSq (R i)) ∧
      (∀ i ≤ k + 1, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
      (∀ i ≤ k + 1, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
      (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
      (∀ i ∈ Finset.Icc 1 k, ∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Ls j)) ∧ IsSumSq (-R i + polyNextExpectation F P μw (R (i - 1)) -
          C (α (i - 1)) + C (α i) + C (β i) - sosDot Ls hsbar)) ∧
      (∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Ls j)) ∧
          IsSumSq (-R (k + 1) + polyNextExpectation F P μw (R k) - sosDot Ls hsbar)) ∧
      (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R (k + 1) - C γ - sosDot L₀ h₀)) := by rfl

private lemma sosDot_elim0 {n : ℕ} :
    sosDot (Fin.elim0 : Fin 0 → MvPolynomial (Fin n) ℝ) Fin.elim0 = 0 := by
  rw [sosDot_def]; simp

/-- Domain-restricted SOS certificate implies `IsTimeVaryingReachAvoidCertOn` (Remark 4). -/
theorem isTimeVaryingReachAvoidCertOn_of_isTimeVaryingSOSCertOn
    {hX : Fin lx → MvPolynomial (Fin n) ℝ} {hr : Fin lr → MvPolynomial (Fin n) ℝ}
    {hu : Fin lu → MvPolynomial (Fin n) ℝ} {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ} {Xs X₀ Xr : Set (Fin n → ℝ)}
    {H : ℕ} {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : basicClosedSet (Set.range hX) \ Xs ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeVaryingSOSCertOn F μw P hX hr hu hsbar h₀ H R α β γ) :
    IsTimeVaryingReachAvoidCertOn (evalPolyDynamics F) μw (evalPolyController P)
      (basicClosedSet (Set.range hX)) Xs X₀ Xr H (fun x i ↦ eval x (R i)) α β γ := by
  rcases hcert with ⟨hpar, hRX, hRr, hRu, ⟨Ls0, hLs0, h0⟩, hstep, ⟨L₀, hL₀, hinit⟩⟩
  rw [isTimeVaryingReachAvoidCertOn_iff]
  refine ⟨fun i _ ↦ MvPolynomial.continuous_eval (R i), hpar, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi x hx
    obtain ⟨LX, hLX, hs⟩ := hRX i hi
    exact eval_nonneg_of_sub_sosDot_isSumSq hLX hs x hx
  · intro i hi x hx
    obtain ⟨Lr, hLr, hs⟩ := hRr i hi
    exact eval_le_of_neg_add_C_sub_sosDot_isSumSq hLr hs x (hXr_sub hx)
  · intro i hi x hx
    obtain ⟨Lu, hLu, hs⟩ := hRu i hi
    exact eval_le_of_neg_add_C_sub_sosDot_isSumSq hLu hs x (hXu_sub hx)
  · intro x hx
    exact eval_le_of_neg_add_C_sub_sosDot_isSumSq hLs0 h0 x (hXsbar_sub hx)
  · intro i hi x hx
    obtain ⟨Ls, hLs, hs⟩ := hstep i hi
    have hnonneg := eval_nonneg_of_sub_sosDot_isSumSq hLs hs x (hXsbar_sub hx)
    simp only [map_add, map_sub, map_neg, eval_C] at hnonneg
    rw [eval_polyNextExpectation F P hmom (R (i - 1)) x] at hnonneg
    linarith
  · intro x hx
    exact le_eval_of_sub_C_sub_sosDot_isSumSq hL₀ hinit x (hX₀_sub hx)

/-- Finite-horizon reach-avoid probability bound from a domain-restricted SOS certificate
(Remark 4). -/
theorem reachAvoidProb_ge_of_isTimeVaryingSOSCertOn [IsProbabilityMeasure μw]
    {hX : Fin lx → MvPolynomial (Fin n) ℝ} {hr : Fin lr → MvPolynomial (Fin n) ℝ}
    {hu : Fin lu → MvPolynomial (Fin n) ℝ} {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ} {Xs X₀ Xr : Set (Fin n → ℝ)}
    {H : ℕ} {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (hXr_Xs : Xr ⊆ Xs)
    (hX₀_X : X₀ ⊆ basicClosedSet (Set.range hX)) (hX₀_ne : X₀.Nonempty)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : basicClosedSet (Set.range hX) \ Xs ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hinv : ∀ x ∈ Xs \ Xr, ∀ᵐ v ∂μw,
      evalPolyDynamics F x (evalPolyController P x) v ∈ basicClosedSet (Set.range hX))
    (hcert : IsTimeVaryingSOSCertOn F μw P hX hr hu hsbar h₀ H R α β γ) :
    γ - (α H + ∑ i ∈ Finset.Icc 1 H, β i) ≤
      reachAvoidProb (evalPolyDynamics F) μw (evalPolyController P) Xr Xsᶜ X₀ (H : ℕ∞) :=
  reachAvoidProb_ge_of_isTimeVaryingReachAvoidCertOn (measurable_closedLoopStep_evalPoly F P)
    hXs hXr hXr_Xs hX₀_X hX₀_ne hinv
    (isTimeVaryingReachAvoidCertOn_of_isTimeVaryingSOSCertOn F μw P hmom hXr_sub hXu_sub
      hXsbar_sub hX₀_sub hcert)

/-- Reach-avoid verification guarantee from a domain-restricted SOS certificate (Remark 4). -/
theorem verifiesReachAvoid_of_isTimeVaryingSOSCertOn [IsProbabilityMeasure μw]
    {hX : Fin lx → MvPolynomial (Fin n) ℝ} {hr : Fin lr → MvPolynomial (Fin n) ℝ}
    {hu : Fin lu → MvPolynomial (Fin n) ℝ} {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ} {Xs X₀ Xr : Set (Fin n → ℝ)}
    {H : ℕ} {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (hXr_Xs : Xr ⊆ Xs)
    (hX₀_X : X₀ ⊆ basicClosedSet (Set.range hX)) (hX₀_ne : X₀.Nonempty)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : basicClosedSet (Set.range hX) \ Xs ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hinv : ∀ x ∈ Xs \ Xr, ∀ᵐ v ∂μw,
      evalPolyDynamics F x (evalPolyController P x) v ∈ basicClosedSet (Set.range hX))
    (hcert : IsTimeVaryingSOSCertOn F μw P hX hr hu hsbar h₀ H R α β γ) :
    VerifiesReachAvoid (evalPolyDynamics F) μw (evalPolyController P) Xs X₀ Xr (H : ℕ∞)
      (γ - (α H + ∑ i ∈ Finset.Icc 1 H, β i)) :=
  verifiesReachAvoid_iff.mpr
    (reachAvoidProb_ge_of_isTimeVaryingSOSCertOn F μw P hmom hXs hXr hXr_Xs hX₀_X hX₀_ne
      hXr_sub hXu_sub hXsbar_sub hX₀_sub hinv hcert)

/-- Global SOS certificate implies `IsTimeVaryingReachAvoidCert` (Theorem 6 proof bridge). -/
theorem isTimeVaryingReachAvoidCert_of_isTimeVaryingSOSCert
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {Xs X₀ Xr : Set (Fin n → ℝ)}
    {H : ℕ} {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : Xsᶜ ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeVaryingSOSCert F μw P hr hu hsbar h₀ H R α β γ) :
    IsTimeVaryingReachAvoidCert (evalPolyDynamics F) μw (evalPolyController P)
      Xs X₀ Xr H (fun x i ↦ eval x (R i)) α β γ := by
  have huniv : basicClosedSet (Set.range (Fin.elim0 : Fin 0 → MvPolynomial (Fin n) ℝ)) =
      Set.univ := by ext x; simp
  rw [isTimeVaryingReachAvoidCert_iff_on_univ, ← huniv]
  refine isTimeVaryingReachAvoidCertOn_of_isTimeVaryingSOSCertOn F μw P hmom hXr_sub
    (by simpa [huniv, ← Set.compl_eq_univ_sdiff] using hXu_sub) hXsbar_sub hX₀_sub ?_
  rcases hcert with ⟨hpar, hRsos, hRr, hRu, h0, hstep, hinit⟩
  exact ⟨hpar, fun i hi ↦ ⟨Fin.elim0, fun j ↦ j.elim0, by simpa [sosDot_elim0] using hRsos i hi⟩,
    hRr, hRu, h0, hstep, hinit⟩

/-- **Repaired Theorem 6**: a feasible solution of the
time-varying bounded-horizon SOS program (with repaired initial constraint
`R H - C γ - L₀ · h₀ ∈ Λ`) certifies the reach-avoid probability lower bound
`γ - (α H + ∑_{i=1}^H β i)`. -/
theorem reachAvoidProb_ge_of_isTimeVaryingSOSCert [IsProbabilityMeasure μw]
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {Xs X₀ Xr : Set (Fin n → ℝ)}
    {H : ℕ} {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (hXr_Xs : Xr ⊆ Xs) (hX₀_ne : X₀.Nonempty)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : Xsᶜ ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeVaryingSOSCert F μw P hr hu hsbar h₀ H R α β γ) :
    γ - (α H + ∑ i ∈ Finset.Icc 1 H, β i) ≤
      reachAvoidProb (evalPolyDynamics F) μw (evalPolyController P) Xr Xsᶜ X₀ (H : ℕ∞) :=
  reachAvoidProb_ge_of_isTimeVaryingReachAvoidCert (measurable_closedLoopStep_evalPoly F P)
    hXs hXr hXr_Xs hX₀_ne
    (isTimeVaryingReachAvoidCert_of_isTimeVaryingSOSCert F μw P hmom hXr_sub hXu_sub
      hXsbar_sub hX₀_sub hcert)

/-- Verification form of repaired Theorem 6. -/
theorem verifiesReachAvoid_of_isTimeVaryingSOSCert [IsProbabilityMeasure μw]
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {Xs X₀ Xr : Set (Fin n → ℝ)}
    {H : ℕ} {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (hXr_Xs : Xr ⊆ Xs) (hX₀_ne : X₀.Nonempty)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : Xsᶜ ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeVaryingSOSCert F μw P hr hu hsbar h₀ H R α β γ) :
    VerifiesReachAvoid (evalPolyDynamics F) μw (evalPolyController P) Xs X₀ Xr (H : ℕ∞)
      (γ - (α H + ∑ i ∈ Finset.Icc 1 H, β i)) :=
  verifiesReachAvoid_iff.mpr
    (reachAvoidProb_ge_of_isTimeVaryingSOSCert F μw P hmom hXs hXr hXr_Xs hX₀_ne
      hXr_sub hXu_sub hXsbar_sub hX₀_sub hcert)

/-- Unbounded-horizon SOS certificate implies `IsTimeVaryingUnboundedCert`. -/
theorem isTimeVaryingUnboundedCert_of_isTimeVaryingUnboundedSOSCert
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {Xs X₀ Xr : Set (Fin n → ℝ)}
    {k : ℕ} {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : Xsᶜ ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeVaryingUnboundedSOSCert F μw P hr hu hsbar h₀ k R α β γ) :
    IsTimeVaryingUnboundedCert (evalPolyDynamics F) μw (evalPolyController P)
      Xs X₀ Xr k (fun x i ↦ eval x (R i)) α β γ := by
  rcases hcert with ⟨hpar, hRsos, hRr, hRu, ⟨Ls0, hLs0, h0⟩, hstep, ⟨Lsk, hLsk, hlast⟩,
    ⟨L₀, hL₀, hinit⟩⟩
  rw [isTimeVaryingUnboundedCert_iff]
  refine ⟨fun i _ ↦ MvPolynomial.continuous_eval (R i), hpar,
    fun i hi x ↦ sos_eval_nonneg (hRsos i hi) x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi x hx; obtain ⟨Lr, hLr, hs⟩ := hRr i hi
    exact eval_le_of_neg_add_C_sub_sosDot_isSumSq hLr hs x (hXr_sub hx)
  · intro i hi x hx; obtain ⟨Lu, hLu, hs⟩ := hRu i hi
    exact eval_le_of_neg_add_C_sub_sosDot_isSumSq hLu hs x (hXu_sub hx)
  · intro x hx; exact eval_le_of_neg_add_C_sub_sosDot_isSumSq hLs0 h0 x (hXsbar_sub hx)
  · intro i hi x hx; obtain ⟨Ls, hLs, hs⟩ := hstep i hi
    have hnonneg := eval_nonneg_of_sub_sosDot_isSumSq hLs hs x (hXsbar_sub hx)
    simp only [map_add, map_sub, map_neg, eval_C] at hnonneg
    rw [eval_polyNextExpectation F P hmom (R (i - 1)) x] at hnonneg; linarith
  · intro x hx
    have hnonneg := eval_nonneg_of_sub_sosDot_isSumSq hLsk hlast x (hXsbar_sub hx)
    simp only [map_add, map_neg] at hnonneg
    rw [eval_polyNextExpectation F P hmom (R k) x] at hnonneg; linarith
  · intro x hx; exact le_eval_of_sub_C_sub_sosDot_isSumSq hL₀ hinit x (hX₀_sub hx)

/-- Infinite-horizon SOS extension of Theorem 6 when `X₀ ⊆ Xs \ Xr`. -/
theorem reachAvoidProb_top_ge_of_isTimeVaryingUnboundedSOSCert_sdiff [IsProbabilityMeasure μw]
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {Xs X₀ Xr : Set (Fin n → ℝ)}
    {k : ℕ} {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (hXr_Xs : Xr ⊆ Xs)
    (hX₀_sdiff : X₀ ⊆ Xs \ Xr) (hX₀_ne : X₀.Nonempty)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : Xsᶜ ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeVaryingUnboundedSOSCert F μw P hr hu hsbar h₀ k R α β γ) :
    γ - (α k + ∑ i ∈ Finset.Icc 1 k, β i) ≤
      reachAvoidProb (evalPolyDynamics F) μw (evalPolyController P) Xr Xsᶜ X₀ ⊤ :=
  reachAvoidProb_top_ge_of_isTimeVaryingUnboundedCert_sdiff (measurable_closedLoopStep_evalPoly F P)
    hXs hXr hXr_Xs hX₀_sdiff hX₀_ne
    (isTimeVaryingUnboundedCert_of_isTimeVaryingUnboundedSOSCert F μw P hmom hXr_sub hXu_sub
      hXsbar_sub hX₀_sub hcert)

/-- Infinite-horizon SOS extension of Theorem 6 for arbitrary nonempty `X₀` via
`max (α k) (α (k + 1))`. -/
theorem reachAvoidProb_top_ge_of_isTimeVaryingUnboundedSOSCert_max [IsProbabilityMeasure μw]
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {Xs X₀ Xr : Set (Fin n → ℝ)}
    {k : ℕ} {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (hXr_Xs : Xr ⊆ Xs) (hX₀_ne : X₀.Nonempty)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : Xsᶜ ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeVaryingUnboundedSOSCert F μw P hr hu hsbar h₀ k R α β γ) :
    γ - (max (α k) (α (k + 1)) + ∑ i ∈ Finset.Icc 1 k, β i) ≤
      reachAvoidProb (evalPolyDynamics F) μw (evalPolyController P) Xr Xsᶜ X₀ ⊤ :=
  reachAvoidProb_top_ge_of_isTimeVaryingUnboundedCert_max (measurable_closedLoopStep_evalPoly F P)
    hXs hXr hXr_Xs hX₀_ne
    (isTimeVaryingUnboundedCert_of_isTimeVaryingUnboundedSOSCert F μw P hmom hXr_sub hXu_sub
      hXsbar_sub hX₀_sub hcert)
end TimeVaryingSOS

/-! ### Section 5.1: Time-varying polynomial feedback controller SOS certificates -/

section TimeVaryingPolicySOS
variable {n m w lx lr lu ls l₀ : ℕ}
  (F : Fin n → MvPolynomial (Fin n ⊕ Fin m ⊕ Fin w) ℝ)
  (μw : Measure (Fin w → ℝ)) (P : ℕ → Fin m → MvPolynomial (Fin n) ℝ)

/-- Domain-restricted time-varying bounded-horizon SOS reach-avoid certificate for a time-varying
polynomial feedback controller `P : ℕ → Fin m → MvPolynomial (Fin n) ℝ`, enforcing
`R i - L_X^i · h_X ∈ Λ` on `basicClosedSet (Set.range hX)`, backward DP step `i` using forward-time
controller `P (H - i)`, and initial constraint `R H - C γ - L₀ · h₀ ∈ Λ`. -/
@[nolint defsWithUnderscore]
def IsTimeVaryingPolicySOSCertOn (hX : Fin lx → MvPolynomial (Fin n) ℝ)
    (hr : Fin lr → MvPolynomial (Fin n) ℝ) (hu : Fin lu → MvPolynomial (Fin n) ℝ)
    (hsbar : Fin ls → MvPolynomial (Fin n) ℝ) (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ)
    (H : ℕ) (R : ℕ → MvPolynomial (Fin n) ℝ) (α β : ℕ → ℝ) (γ : ℝ) : Prop :=
  (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
  (∀ i ≤ H, ∃ LX : Fin lx → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (LX j)) ∧ IsSumSq (R i - sosDot LX hX)) ∧
  (∀ i ≤ H, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
  (∀ i ≤ H, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
  (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
  (∀ i ∈ Finset.Icc 1 H, ∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Ls j)) ∧ IsSumSq (-R i + polyNextExpectation F (P (H - i)) μw (R (i - 1)) -
      C (α (i - 1)) + C (α i) + C (β i) - sosDot Ls hsbar)) ∧
  (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R H - C γ - sosDot L₀ h₀))

theorem isTimeVaryingPolicySOSCertOn_def : IsTimeVaryingPolicySOSCertOn F μw P =
    fun (hX : Fin lx → MvPolynomial (Fin n) ℝ) (hr : Fin lr → MvPolynomial (Fin n) ℝ)
      (hu : Fin lu → MvPolynomial (Fin n) ℝ) (hsbar : Fin ls → MvPolynomial (Fin n) ℝ)
      (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ) H R α β γ ↦
    (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
    (∀ i ≤ H, ∃ LX : Fin lx → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (LX j)) ∧ IsSumSq (R i - sosDot LX hX)) ∧
    (∀ i ≤ H, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
    (∀ i ≤ H, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
    (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
    (∀ i ∈ Finset.Icc 1 H, ∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Ls j)) ∧ IsSumSq (-R i + polyNextExpectation F (P (H - i)) μw (R (i - 1)) -
        C (α (i - 1)) + C (α i) + C (β i) - sosDot Ls hsbar)) ∧
    (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R H - C γ - sosDot L₀ h₀)) := by rfl

@[simp, grind =] theorem isTimeVaryingPolicySOSCertOn_iff
    {hX : Fin lx → MvPolynomial (Fin n) ℝ} {hr : Fin lr → MvPolynomial (Fin n) ℝ}
    {hu : Fin lu → MvPolynomial (Fin n) ℝ} {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ} {H : ℕ} {R : ℕ → MvPolynomial (Fin n) ℝ}
    {α β : ℕ → ℝ} {γ : ℝ} :
    IsTimeVaryingPolicySOSCertOn F μw P hX hr hu hsbar h₀ H R α β γ ↔
      (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
      (∀ i ≤ H, ∃ LX : Fin lx → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (LX j)) ∧ IsSumSq (R i - sosDot LX hX)) ∧
      (∀ i ≤ H, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
      (∀ i ≤ H, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
      (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
      (∀ i ∈ Finset.Icc 1 H, ∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Ls j)) ∧ IsSumSq (-R i + polyNextExpectation F (P (H - i)) μw (R (i - 1)) -
          C (α (i - 1)) + C (α i) + C (β i) - sosDot Ls hsbar)) ∧
      (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R H - C γ - sosDot L₀ h₀)) := by rfl

/-- Global time-varying bounded-horizon SOS reach-avoid certificate for a time-varying polynomial
feedback controller `P : ℕ → Fin m → MvPolynomial (Fin n) ℝ`, enforcing `R i ∈ Λ` globally,
backward DP step `i` using forward-time controller `P (H - i)`, and initial constraint
`R H - C γ - L₀ · h₀ ∈ Λ`. -/
@[nolint defsWithUnderscore]
def IsTimeVaryingPolicySOSCert (hr : Fin lr → MvPolynomial (Fin n) ℝ)
    (hu : Fin lu → MvPolynomial (Fin n) ℝ) (hsbar : Fin ls → MvPolynomial (Fin n) ℝ)
    (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ)
    (H : ℕ) (R : ℕ → MvPolynomial (Fin n) ℝ) (α β : ℕ → ℝ) (γ : ℝ) : Prop :=
  (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
  (∀ i ≤ H, IsSumSq (R i)) ∧
  (∀ i ≤ H, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
  (∀ i ≤ H, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
  (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
  (∀ i ∈ Finset.Icc 1 H, ∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Ls j)) ∧ IsSumSq (-R i + polyNextExpectation F (P (H - i)) μw (R (i - 1)) -
      C (α (i - 1)) + C (α i) + C (β i) - sosDot Ls hsbar)) ∧
  (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R H - C γ - sosDot L₀ h₀))

theorem isTimeVaryingPolicySOSCert_def : IsTimeVaryingPolicySOSCert F μw P =
    fun (hr : Fin lr → MvPolynomial (Fin n) ℝ) (hu : Fin lu → MvPolynomial (Fin n) ℝ)
      (hsbar : Fin ls → MvPolynomial (Fin n) ℝ) (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ)
      H R α β γ ↦
    (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
    (∀ i ≤ H, IsSumSq (R i)) ∧
    (∀ i ≤ H, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
    (∀ i ≤ H, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
    (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
    (∀ i ∈ Finset.Icc 1 H, ∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Ls j)) ∧ IsSumSq (-R i + polyNextExpectation F (P (H - i)) μw (R (i - 1)) -
        C (α (i - 1)) + C (α i) + C (β i) - sosDot Ls hsbar)) ∧
    (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R H - C γ - sosDot L₀ h₀)) := by rfl

@[simp, grind =] theorem isTimeVaryingPolicySOSCert_iff
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {H : ℕ} {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ} :
    IsTimeVaryingPolicySOSCert F μw P hr hu hsbar h₀ H R α β γ ↔
      (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
      (∀ i ≤ H, IsSumSq (R i)) ∧
      (∀ i ≤ H, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
      (∀ i ≤ H, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
      (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
      (∀ i ∈ Finset.Icc 1 H, ∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Ls j)) ∧ IsSumSq (-R i + polyNextExpectation F (P (H - i)) μw (R (i - 1)) -
          C (α (i - 1)) + C (α i) + C (β i) - sosDot Ls hsbar)) ∧
      (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R H - C γ - sosDot L₀ h₀)) := by rfl

/-- Domain-restricted time-varying policy SOS certificate implies
`IsTimeVaryingPolicyReachAvoidCertOn`. -/
theorem isTimeVaryingPolicyReachAvoidCertOn_of_isTimeVaryingPolicySOSCertOn
    {hX : Fin lx → MvPolynomial (Fin n) ℝ} {hr : Fin lr → MvPolynomial (Fin n) ℝ}
    {hu : Fin lu → MvPolynomial (Fin n) ℝ} {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ} {Xs X₀ Xr : Set (Fin n → ℝ)}
    {H : ℕ} {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : basicClosedSet (Set.range hX) \ Xs ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeVaryingPolicySOSCertOn F μw P hX hr hu hsbar h₀ H R α β γ) :
    IsTimeVaryingPolicyReachAvoidCertOn (evalPolyDynamics F) μw
      (fun t ↦ evalPolyController (P t)) (basicClosedSet (Set.range hX)) Xs X₀ Xr H
      (fun x i ↦ eval x (R i)) α β γ := by
  rcases hcert with ⟨hpar, hRX, hRr, hRu, ⟨Ls0, hLs0, h0⟩, hstep, ⟨L₀, hL₀, hinit⟩⟩
  rw [isTimeVaryingPolicyReachAvoidCertOn_iff]
  refine ⟨fun i _ ↦ MvPolynomial.continuous_eval (R i), hpar, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi x hx
    obtain ⟨LX, hLX, hs⟩ := hRX i hi
    exact eval_nonneg_of_sub_sosDot_isSumSq hLX hs x hx
  · intro i hi x hx
    obtain ⟨Lr, hLr, hs⟩ := hRr i hi
    exact eval_le_of_neg_add_C_sub_sosDot_isSumSq hLr hs x (hXr_sub hx)
  · intro i hi x hx
    obtain ⟨Lu, hLu, hs⟩ := hRu i hi
    exact eval_le_of_neg_add_C_sub_sosDot_isSumSq hLu hs x (hXu_sub hx)
  · intro x hx
    exact eval_le_of_neg_add_C_sub_sosDot_isSumSq hLs0 h0 x (hXsbar_sub hx)
  · intro i hi x hx
    obtain ⟨Ls, hLs, hs⟩ := hstep i hi
    have hnonneg := eval_nonneg_of_sub_sosDot_isSumSq hLs hs x (hXsbar_sub hx)
    simp only [map_add, map_sub, map_neg, eval_C] at hnonneg
    rw [eval_polyNextExpectation F (P (H - i)) hmom (R (i - 1)) x] at hnonneg
    linarith
  · intro x hx
    exact le_eval_of_sub_C_sub_sosDot_isSumSq hL₀ hinit x (hX₀_sub hx)

/-- Finite-horizon reach-avoid probability lower bound from a domain-restricted time-varying
polynomial feedback controller SOS certificate. -/
theorem reachAvoidProb_ge_of_isTimeVaryingPolicySOSCertOn [IsProbabilityMeasure μw]
    {hX : Fin lx → MvPolynomial (Fin n) ℝ} {hr : Fin lr → MvPolynomial (Fin n) ℝ}
    {hu : Fin lu → MvPolynomial (Fin n) ℝ} {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ} {Xs X₀ Xr : Set (Fin n → ℝ)}
    {H : ℕ} {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (hXr_Xs : Xr ⊆ Xs)
    (hX₀_X : X₀ ⊆ basicClosedSet (Set.range hX)) (hX₀_ne : X₀.Nonempty)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : basicClosedSet (Set.range hX) \ Xs ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hinv : ∀ t, ∀ x ∈ Xs \ Xr, ∀ᵐ v ∂μw,
      evalPolyDynamics F x (evalPolyController (P t) x) v ∈ basicClosedSet (Set.range hX))
    (hcert : IsTimeVaryingPolicySOSCertOn F μw P hX hr hu hsbar h₀ H R α β γ) :
    γ - (α H + ∑ i ∈ Finset.Icc 1 H, β i) ≤
      timeVaryingReachAvoidProb (evalPolyDynamics F) μw
        (fun t ↦ evalPolyController (P t)) Xr Xsᶜ X₀ (H : ℕ∞) :=
  reachAvoidProb_ge_of_isTimeVaryingPolicyReachAvoidCertOn
    (fun t ↦ measurable_closedLoopStep_evalPoly F (P t)) hXs hXr hXr_Xs hX₀_X hX₀_ne hinv
    (isTimeVaryingPolicyReachAvoidCertOn_of_isTimeVaryingPolicySOSCertOn F μw P hmom hXr_sub
      hXu_sub hXsbar_sub hX₀_sub hcert)

/-- Reach-avoid verification guarantee from a domain-restricted time-varying polynomial feedback
controller SOS certificate. -/
theorem verifiesTimeVaryingReachAvoid_of_isTimeVaryingPolicySOSCertOn [IsProbabilityMeasure μw]
    {hX : Fin lx → MvPolynomial (Fin n) ℝ} {hr : Fin lr → MvPolynomial (Fin n) ℝ}
    {hu : Fin lu → MvPolynomial (Fin n) ℝ} {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ} {Xs X₀ Xr : Set (Fin n → ℝ)}
    {H : ℕ} {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (hXr_Xs : Xr ⊆ Xs)
    (hX₀_X : X₀ ⊆ basicClosedSet (Set.range hX)) (hX₀_ne : X₀.Nonempty)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : basicClosedSet (Set.range hX) \ Xs ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hinv : ∀ t, ∀ x ∈ Xs \ Xr, ∀ᵐ v ∂μw,
      evalPolyDynamics F x (evalPolyController (P t) x) v ∈ basicClosedSet (Set.range hX))
    (hcert : IsTimeVaryingPolicySOSCertOn F μw P hX hr hu hsbar h₀ H R α β γ) :
    VerifiesTimeVaryingReachAvoid (evalPolyDynamics F) μw
      (fun t ↦ evalPolyController (P t)) Xs X₀ Xr (H : ℕ∞)
      (γ - (α H + ∑ i ∈ Finset.Icc 1 H, β i)) :=
  verifiesTimeVaryingReachAvoid_iff.mpr
    (reachAvoidProb_ge_of_isTimeVaryingPolicySOSCertOn F μw P hmom hXs hXr hXr_Xs hX₀_X hX₀_ne
      hXr_sub hXu_sub hXsbar_sub hX₀_sub hinv hcert)

/-- Global time-varying policy SOS certificate implies `IsTimeVaryingPolicyReachAvoidCert`. -/
theorem isTimeVaryingPolicyReachAvoidCert_of_isTimeVaryingPolicySOSCert
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {Xs X₀ Xr : Set (Fin n → ℝ)}
    {H : ℕ} {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : Xsᶜ ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeVaryingPolicySOSCert F μw P hr hu hsbar h₀ H R α β γ) :
    IsTimeVaryingPolicyReachAvoidCert (evalPolyDynamics F) μw
      (fun t ↦ evalPolyController (P t)) Xs X₀ Xr H (fun x i ↦ eval x (R i)) α β γ := by
  have huniv : basicClosedSet (Set.range (Fin.elim0 : Fin 0 → MvPolynomial (Fin n) ℝ)) =
      Set.univ := by ext x; simp
  rw [isTimeVaryingPolicyReachAvoidCert_iff_on_univ, ← huniv]
  refine isTimeVaryingPolicyReachAvoidCertOn_of_isTimeVaryingPolicySOSCertOn F μw P hmom hXr_sub
    (by simpa [huniv, ← Set.compl_eq_univ_sdiff] using hXu_sub) hXsbar_sub hX₀_sub ?_
  rcases hcert with ⟨hpar, hRsos, hRr, hRu, h0, hstep, hinit⟩
  exact ⟨hpar, fun i hi ↦ ⟨Fin.elim0, fun j ↦ j.elim0, by simpa [sosDot_elim0] using hRsos i hi⟩,
    hRr, hRu, h0, hstep, hinit⟩

/-- Finite-horizon reach-avoid probability lower bound from a global time-varying polynomial
feedback controller SOS certificate. -/
theorem reachAvoidProb_ge_of_isTimeVaryingPolicySOSCert [IsProbabilityMeasure μw]
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {Xs X₀ Xr : Set (Fin n → ℝ)}
    {H : ℕ} {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (hXr_Xs : Xr ⊆ Xs) (hX₀_ne : X₀.Nonempty)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : Xsᶜ ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeVaryingPolicySOSCert F μw P hr hu hsbar h₀ H R α β γ) :
    γ - (α H + ∑ i ∈ Finset.Icc 1 H, β i) ≤
      timeVaryingReachAvoidProb (evalPolyDynamics F) μw
        (fun t ↦ evalPolyController (P t)) Xr Xsᶜ X₀ (H : ℕ∞) :=
  reachAvoidProb_ge_of_isTimeVaryingPolicyReachAvoidCert
    (fun t ↦ measurable_closedLoopStep_evalPoly F (P t)) hXs hXr hXr_Xs hX₀_ne
    (isTimeVaryingPolicyReachAvoidCert_of_isTimeVaryingPolicySOSCert F μw P hmom hXr_sub hXu_sub
      hXsbar_sub hX₀_sub hcert)

/-- Verification form of the global time-varying polynomial feedback controller SOS reach-avoid
certificate guarantee. -/
theorem verifiesTimeVaryingReachAvoid_of_isTimeVaryingPolicySOSCert [IsProbabilityMeasure μw]
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {Xs X₀ Xr : Set (Fin n → ℝ)}
    {H : ℕ} {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (hXr_Xs : Xr ⊆ Xs) (hX₀_ne : X₀.Nonempty)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : Xsᶜ ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeVaryingPolicySOSCert F μw P hr hu hsbar h₀ H R α β γ) :
    VerifiesTimeVaryingReachAvoid (evalPolyDynamics F) μw
      (fun t ↦ evalPolyController (P t)) Xs X₀ Xr (H : ℕ∞)
      (γ - (α H + ∑ i ∈ Finset.Icc 1 H, β i)) :=
  verifiesTimeVaryingReachAvoid_iff.mpr
    (reachAvoidProb_ge_of_isTimeVaryingPolicySOSCert F μw P hmom hXs hXr hXr_Xs hX₀_ne
      hXr_sub hXu_sub hXsbar_sub hX₀_sub hcert)
end TimeVaryingPolicySOS

/-! ### Section 5.1: Time-invariant SOS certificates (Corollary 7) -/

section TimeInvariantSOS
variable {n m w lx lr lu ls l₀ : ℕ}
  (F : Fin n → MvPolynomial (Fin n ⊕ Fin m ⊕ Fin w) ℝ)
  (μw : Measure (Fin w → ℝ)) (P : Fin m → MvPolynomial (Fin n) ℝ)

/-- Domain-restricted time-invariant SOS reach-avoid certificate on `basicClosedSet (Set.range hX)`
with repaired initial constraint `R - C γ - L₀ · h₀ ∈ Λ`. -/
@[nolint defsWithUnderscore]
def IsTimeInvariantSOSCertOn (hX : Fin lx → MvPolynomial (Fin n) ℝ)
    (hr : Fin lr → MvPolynomial (Fin n) ℝ) (hu : Fin lu → MvPolynomial (Fin n) ℝ)
    (hsbar : Fin ls → MvPolynomial (Fin n) ℝ) (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ)
    (R : MvPolynomial (Fin n) ℝ) (α β γ : ℝ) : Prop :=
  (0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ) ∧
  (∃ LX : Fin lx → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (LX j)) ∧ IsSumSq (R - sosDot LX hX)) ∧
  (∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R + C (1 + α) - sosDot Lr hr)) ∧
  (∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R + C α - sosDot Lu hu)) ∧
  (∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Ls j)) ∧ IsSumSq (-R + polyNextExpectation F P μw R + C β - sosDot Ls hsbar)) ∧
  (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R - C γ - sosDot L₀ h₀))

theorem isTimeInvariantSOSCertOn_def : IsTimeInvariantSOSCertOn F μw P =
    fun (hX : Fin lx → MvPolynomial (Fin n) ℝ) (hr : Fin lr → MvPolynomial (Fin n) ℝ)
      (hu : Fin lu → MvPolynomial (Fin n) ℝ) (hsbar : Fin ls → MvPolynomial (Fin n) ℝ)
      (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ) R α β γ ↦
    (0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ) ∧
    (∃ LX : Fin lx → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (LX j)) ∧ IsSumSq (R - sosDot LX hX)) ∧
    (∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R + C (1 + α) - sosDot Lr hr)) ∧
    (∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R + C α - sosDot Lu hu)) ∧
    (∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Ls j)) ∧
        IsSumSq (-R + polyNextExpectation F P μw R + C β - sosDot Ls hsbar)) ∧
    (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R - C γ - sosDot L₀ h₀)) := by rfl

@[simp, grind =] theorem isTimeInvariantSOSCertOn_iff
    {hX : Fin lx → MvPolynomial (Fin n) ℝ} {hr : Fin lr → MvPolynomial (Fin n) ℝ}
    {hu : Fin lu → MvPolynomial (Fin n) ℝ} {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ} {R : MvPolynomial (Fin n) ℝ} {α β γ : ℝ} :
    IsTimeInvariantSOSCertOn F μw P hX hr hu hsbar h₀ R α β γ ↔
      (0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ) ∧
      (∃ LX : Fin lx → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (LX j)) ∧ IsSumSq (R - sosDot LX hX)) ∧
      (∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R + C (1 + α) - sosDot Lr hr)) ∧
      (∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R + C α - sosDot Lu hu)) ∧
      (∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Ls j)) ∧
          IsSumSq (-R + polyNextExpectation F P μw R + C β - sosDot Ls hsbar)) ∧
      (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R - C γ - sosDot L₀ h₀)) := by rfl

/-- Global time-invariant SOS reach-avoid certificate (repaired Corollary 7). -/
@[nolint defsWithUnderscore]
def IsTimeInvariantSOSCert (hr : Fin lr → MvPolynomial (Fin n) ℝ)
    (hu : Fin lu → MvPolynomial (Fin n) ℝ) (hsbar : Fin ls → MvPolynomial (Fin n) ℝ)
    (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ)
    (R : MvPolynomial (Fin n) ℝ) (α β γ : ℝ) : Prop :=
  (0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ) ∧ IsSumSq R ∧
  (∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R + C (1 + α) - sosDot Lr hr)) ∧
  (∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R + C α - sosDot Lu hu)) ∧
  (∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Ls j)) ∧ IsSumSq (-R + polyNextExpectation F P μw R + C β - sosDot Ls hsbar)) ∧
  (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R - C γ - sosDot L₀ h₀))

theorem isTimeInvariantSOSCert_def : IsTimeInvariantSOSCert F μw P =
    fun (hr : Fin lr → MvPolynomial (Fin n) ℝ) (hu : Fin lu → MvPolynomial (Fin n) ℝ)
      (hsbar : Fin ls → MvPolynomial (Fin n) ℝ) (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ)
      R α β γ ↦
    (0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ) ∧ IsSumSq R ∧
    (∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R + C (1 + α) - sosDot Lr hr)) ∧
    (∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R + C α - sosDot Lu hu)) ∧
    (∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Ls j)) ∧
        IsSumSq (-R + polyNextExpectation F P μw R + C β - sosDot Ls hsbar)) ∧
    (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R - C γ - sosDot L₀ h₀)) := by rfl

@[simp, grind =] theorem isTimeInvariantSOSCert_iff
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {R : MvPolynomial (Fin n) ℝ} {α β γ : ℝ} :
    IsTimeInvariantSOSCert F μw P hr hu hsbar h₀ R α β γ ↔
      (0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ) ∧ IsSumSq R ∧
      (∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R + C (1 + α) - sosDot Lr hr)) ∧
      (∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R + C α - sosDot Lu hu)) ∧
      (∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Ls j)) ∧
          IsSumSq (-R + polyNextExpectation F P μw R + C β - sosDot Ls hsbar)) ∧
      (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R - C γ - sosDot L₀ h₀)) := by rfl

/-- Domain-restricted time-invariant SOS certificate implies `IsTimeInvariantReachAvoidCertOn`. -/
theorem isTimeInvariantReachAvoidCertOn_of_isTimeInvariantSOSCertOn
    {hX : Fin lx → MvPolynomial (Fin n) ℝ} {hr : Fin lr → MvPolynomial (Fin n) ℝ}
    {hu : Fin lu → MvPolynomial (Fin n) ℝ} {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ} {Xs X₀ Xr : Set (Fin n → ℝ)}
    {R : MvPolynomial (Fin n) ℝ} {α β γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : basicClosedSet (Set.range hX) \ Xs ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeInvariantSOSCertOn F μw P hX hr hu hsbar h₀ R α β γ) :
    IsTimeInvariantReachAvoidCertOn (evalPolyDynamics F) μw (evalPolyController P)
      (basicClosedSet (Set.range hX)) Xs X₀ Xr (fun x ↦ eval x R) α β γ := by
  rcases hcert with ⟨hpar, ⟨LX, hLX, hsX⟩, ⟨Lr, hLr, hsr⟩, ⟨Lu, hLu, hsu⟩, ⟨Ls, hLs, hss⟩,
    ⟨L₀, hL₀, hs0⟩⟩
  rw [isTimeInvariantReachAvoidCertOn_iff]
  refine ⟨MvPolynomial.continuous_eval R, hpar,
    fun x hx ↦ eval_nonneg_of_sub_sosDot_isSumSq hLX hsX x hx,
    fun x hx ↦ eval_le_of_neg_add_C_sub_sosDot_isSumSq hLr hsr x (hXr_sub hx),
    fun x hx ↦ eval_le_of_neg_add_C_sub_sosDot_isSumSq hLu hsu x (hXu_sub hx),
    fun x hx ↦ ?_,
    fun x hx ↦ le_eval_of_sub_C_sub_sosDot_isSumSq hL₀ hs0 x (hX₀_sub hx)⟩
  have hnonneg := eval_nonneg_of_sub_sosDot_isSumSq hLs hss x (hXsbar_sub hx)
  simp only [map_add, map_neg, eval_C] at hnonneg
  rw [eval_polyNextExpectation F P hmom R x] at hnonneg; linarith

/-- **Repaired Corollary 7 (domain-restricted, finite horizon with non-exit remainder)** on
`X = basicClosedSet (Set.range hX)` (Remark 4). -/
theorem reachAvoidProb_natCast_ge_of_isTimeInvariantSOSCertOn [IsProbabilityMeasure μw]
    {hX : Fin lx → MvPolynomial (Fin n) ℝ} {hr : Fin lr → MvPolynomial (Fin n) ℝ}
    {hu : Fin lu → MvPolynomial (Fin n) ℝ} {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ} {Xs X₀ Xr : Set (Fin n → ℝ)}
    {R : MvPolynomial (Fin n) ℝ} {α β γ M : ℝ} (H : ℕ)
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (hXr_Xs : Xr ⊆ Xs)
    (hX₀_X : X₀ ⊆ basicClosedSet (Set.range hX)) (hX₀_ne : X₀.Nonempty)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : basicClosedSet (Set.range hX) \ Xs ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hinv : ∀ x ∈ Xs \ Xr, ∀ᵐ v ∂μw,
      evalPolyDynamics F x (evalPolyController P x) v ∈ basicClosedSet (Set.range hX))
    (hcert : IsTimeInvariantSOSCertOn F μw P hX hr hu hsbar h₀ R α β γ)
    (hM_nonneg : 0 ≤ M) (hM : ∀ x ∈ Xs \ Xr, eval x R ≤ M + α) :
    γ - α - (H : ℝ) * β -
        M * sSup (staySafeDiffProb (evalPolyDynamics F) μw (evalPolyController P) Xs Xr H '' X₀) ≤
      reachAvoidProb (evalPolyDynamics F) μw (evalPolyController P) Xr Xsᶜ X₀ (H : ℕ∞) :=
  reachAvoidProb_natCast_ge_of_isTimeInvariantReachAvoidCertOn
    (measurable_closedLoopStep_evalPoly F P) hXs hXr hXr_Xs hX₀_X hX₀_ne hinv
    (isTimeInvariantReachAvoidCertOn_of_isTimeInvariantSOSCertOn F μw P hmom hXr_sub hXu_sub
      hXsbar_sub hX₀_sub hcert) hM_nonneg hM H

/-- **Repaired Corollary 7 (domain-restricted, infinite horizon `β = 0` on compact `Xs` with
a.s. exit)** on `X = basicClosedSet (Set.range hX)` (Remark 4). -/
theorem reachAvoidProb_top_ge_of_isTimeInvariantSOSCertOn_of_isCompact [IsProbabilityMeasure μw]
    {hX : Fin lx → MvPolynomial (Fin n) ℝ} {hr : Fin lr → MvPolynomial (Fin n) ℝ}
    {hu : Fin lu → MvPolynomial (Fin n) ℝ} {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ} {Xs X₀ Xr : Set (Fin n → ℝ)}
    {R : MvPolynomial (Fin n) ℝ} {α β γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXs : IsCompact Xs) (hXr : MeasurableSet Xr) (hXr_Xs : Xr ⊆ Xs)
    (hX₀_X : X₀ ⊆ basicClosedSet (Set.range hX)) (hX₀_ne : X₀.Nonempty)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : basicClosedSet (Set.range hX) \ Xs ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hinv : ∀ x ∈ Xs \ Xr, ∀ᵐ v ∂μw,
      evalPolyDynamics F x (evalPolyController P x) v ∈ basicClosedSet (Set.range hX))
    (hcert : IsTimeInvariantSOSCertOn F μw P hX hr hu hsbar h₀ R α β γ) (hβ : β = 0)
    (htend : ∀ x₀ ∈ X₀, Tendsto (fun k ↦
      staySafeDiffProb (evalPolyDynamics F) μw (evalPolyController P) Xs Xr k x₀) atTop (𝓝 0)) :
    γ - α ≤ reachAvoidProb (evalPolyDynamics F) μw (evalPolyController P) Xr Xsᶜ X₀ ⊤ :=
  reachAvoidProb_top_ge_of_isTimeInvariantReachAvoidCertOn_of_isCompact
    (measurable_closedLoopStep_evalPoly F P) hXs hXr hXr_Xs hX₀_X hX₀_ne hinv
    (isTimeInvariantReachAvoidCertOn_of_isTimeInvariantSOSCertOn F μw P hmom hXr_sub hXu_sub
      hXsbar_sub hX₀_sub hcert) hβ htend

/-- Domain-restricted infinite-horizon verification form of repaired Corollary 7 on compact `Xs`. -/
theorem verifiesReachAvoid_top_of_isTimeInvariantSOSCertOn_of_isCompact [IsProbabilityMeasure μw]
    {hX : Fin lx → MvPolynomial (Fin n) ℝ} {hr : Fin lr → MvPolynomial (Fin n) ℝ}
    {hu : Fin lu → MvPolynomial (Fin n) ℝ} {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ} {Xs X₀ Xr : Set (Fin n → ℝ)}
    {R : MvPolynomial (Fin n) ℝ} {α β γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXs : IsCompact Xs) (hXr : MeasurableSet Xr) (hXr_Xs : Xr ⊆ Xs)
    (hX₀_X : X₀ ⊆ basicClosedSet (Set.range hX)) (hX₀_ne : X₀.Nonempty)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : basicClosedSet (Set.range hX) \ Xs ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hinv : ∀ x ∈ Xs \ Xr, ∀ᵐ v ∂μw,
      evalPolyDynamics F x (evalPolyController P x) v ∈ basicClosedSet (Set.range hX))
    (hcert : IsTimeInvariantSOSCertOn F μw P hX hr hu hsbar h₀ R α β γ) (hβ : β = 0)
    (htend : ∀ x₀ ∈ X₀, Tendsto (fun k ↦
      staySafeDiffProb (evalPolyDynamics F) μw (evalPolyController P) Xs Xr k x₀) atTop (𝓝 0)) :
    VerifiesReachAvoid (evalPolyDynamics F) μw (evalPolyController P) Xs X₀ Xr ⊤ (γ - α) :=
  verifiesReachAvoid_iff.mpr
    (reachAvoidProb_top_ge_of_isTimeInvariantSOSCertOn_of_isCompact F μw P hmom hXs hXr hXr_Xs
      hX₀_X hX₀_ne hXr_sub hXu_sub hXsbar_sub hX₀_sub hinv hcert hβ htend)

/-- Global time-invariant SOS certificate implies `IsTimeInvariantReachAvoidCert`. -/
theorem isTimeInvariantReachAvoidCert_of_isTimeInvariantSOSCert
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {Xs X₀ Xr : Set (Fin n → ℝ)}
    {R : MvPolynomial (Fin n) ℝ} {α β γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : Xsᶜ ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeInvariantSOSCert F μw P hr hu hsbar h₀ R α β γ) :
    IsTimeInvariantReachAvoidCert (evalPolyDynamics F) μw (evalPolyController P)
      Xs X₀ Xr (fun x ↦ eval x R) α β γ := by
  have huniv : basicClosedSet (Set.range (Fin.elim0 : Fin 0 → MvPolynomial (Fin n) ℝ)) =
      Set.univ := by ext x; simp
  rw [isTimeInvariantReachAvoidCert_iff_on_univ, ← huniv]
  refine isTimeInvariantReachAvoidCertOn_of_isTimeInvariantSOSCertOn F μw P hmom hXr_sub
    (by simpa [huniv, ← Set.compl_eq_univ_sdiff] using hXu_sub) hXsbar_sub hX₀_sub ?_
  rcases hcert with ⟨hpar, hRsos, hRr, hRu, hstep, hinit⟩
  exact ⟨hpar, ⟨Fin.elim0, fun j ↦ j.elim0, by simpa [sosDot_elim0] using hRsos⟩, hRr, hRu,
    hstep, hinit⟩

/-- **Repaired Corollary 7 (finite horizon with non-exit remainder)**:
certifies `γ - α - H β - M · sup_{x₀ ∈ X₀} S_H(x₀) ≤ P_reach(H)`. -/
theorem reachAvoidProb_natCast_ge_of_isTimeInvariantSOSCert [IsProbabilityMeasure μw]
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {Xs X₀ Xr : Set (Fin n → ℝ)}
    {R : MvPolynomial (Fin n) ℝ} {α β γ M : ℝ} (H : ℕ)
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (hXr_Xs : Xr ⊆ Xs) (hX₀_ne : X₀.Nonempty)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : Xsᶜ ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeInvariantSOSCert F μw P hr hu hsbar h₀ R α β γ)
    (hM_nonneg : 0 ≤ M) (hM : ∀ x ∈ Xs \ Xr, eval x R ≤ M + α) :
    γ - α - (H : ℝ) * β -
        M * sSup (staySafeDiffProb (evalPolyDynamics F) μw (evalPolyController P) Xs Xr H '' X₀) ≤
      reachAvoidProb (evalPolyDynamics F) μw (evalPolyController P) Xr Xsᶜ X₀ (H : ℕ∞) :=
  reachAvoidProb_natCast_ge_of_isTimeInvariantReachAvoidCert
    (measurable_closedLoopStep_evalPoly F P) hXs hXr hXr_Xs hX₀_ne
    (isTimeInvariantReachAvoidCert_of_isTimeInvariantSOSCert F μw P hmom hXr_sub hXu_sub
      hXsbar_sub hX₀_sub hcert) hM_nonneg hM H

/-- **Repaired Corollary 7 (exact finite-horizon bound `γ - α - H β`)**: when the step-0 SOS
constraint `-R + C α - Ls0 · hsbar ∈ Λ` also holds, the remainder vanishes (`M = 0`). -/
theorem reachAvoidProb_natCast_ge_of_isTimeInvariantSOSCert_of_stepZero [IsProbabilityMeasure μw]
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {Xs X₀ Xr : Set (Fin n → ℝ)}
    {R : MvPolynomial (Fin n) ℝ} {α β γ : ℝ} (H : ℕ)
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (hXr_Xs : Xr ⊆ Xs) (hX₀_ne : X₀.Nonempty)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : Xsᶜ ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeInvariantSOSCert F μw P hr hu hsbar h₀ R α β γ)
    (hstep0 : ∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R + C α - sosDot Ls0 hsbar)) :
    γ - α - (H : ℝ) * β ≤
      reachAvoidProb (evalPolyDynamics F) μw (evalPolyController P) Xr Xsᶜ X₀ (H : ℕ∞) := by
  obtain ⟨Ls0, hLs0, hs0⟩ := hstep0
  have h := reachAvoidProb_natCast_ge_of_isTimeInvariantSOSCert F μw P (M := 0) H hmom hXs hXr
    hXr_Xs hX₀_ne hXr_sub hXu_sub hXsbar_sub hX₀_sub hcert le_rfl fun x hx ↦ by
      simpa using eval_le_of_neg_add_C_sub_sosDot_isSumSq hLs0 hs0 x (hXsbar_sub hx)
  simpa using h

/-- **Repaired Corollary 7 (infinite horizon `β = 0` on compact `Xs` with a.s. exit)**: certifies
`γ - α ≤ P_reach(⊤)`. -/
theorem reachAvoidProb_top_ge_of_isTimeInvariantSOSCert_of_isCompact [IsProbabilityMeasure μw]
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {Xs X₀ Xr : Set (Fin n → ℝ)}
    {R : MvPolynomial (Fin n) ℝ} {α β γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXs : IsCompact Xs) (hXr : MeasurableSet Xr) (hXr_Xs : Xr ⊆ Xs) (hX₀_ne : X₀.Nonempty)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : Xsᶜ ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeInvariantSOSCert F μw P hr hu hsbar h₀ R α β γ) (hβ : β = 0)
    (htend : ∀ x₀ ∈ X₀, Tendsto (fun k ↦
      staySafeDiffProb (evalPolyDynamics F) μw (evalPolyController P) Xs Xr k x₀) atTop (𝓝 0)) :
    γ - α ≤ reachAvoidProb (evalPolyDynamics F) μw (evalPolyController P) Xr Xsᶜ X₀ ⊤ :=
  reachAvoidProb_top_ge_of_isTimeInvariantReachAvoidCert_of_isCompact
    (measurable_closedLoopStep_evalPoly F P) hXs hXr hXr_Xs hX₀_ne
    (isTimeInvariantReachAvoidCert_of_isTimeInvariantSOSCert F μw P hmom hXr_sub hXu_sub
      hXsbar_sub hX₀_sub hcert) hβ htend

/-- Infinite-horizon verification form of repaired Corollary 7 on compact `Xs`. -/
theorem verifiesReachAvoid_top_of_isTimeInvariantSOSCert_of_isCompact [IsProbabilityMeasure μw]
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {Xs X₀ Xr : Set (Fin n → ℝ)}
    {R : MvPolynomial (Fin n) ℝ} {α β γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXs : IsCompact Xs) (hXr : MeasurableSet Xr) (hXr_Xs : Xr ⊆ Xs) (hX₀_ne : X₀.Nonempty)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : Xsᶜ ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeInvariantSOSCert F μw P hr hu hsbar h₀ R α β γ) (hβ : β = 0)
    (htend : ∀ x₀ ∈ X₀, Tendsto (fun k ↦
      staySafeDiffProb (evalPolyDynamics F) μw (evalPolyController P) Xs Xr k x₀) atTop (𝓝 0)) :
    VerifiesReachAvoid (evalPolyDynamics F) μw (evalPolyController P) Xs X₀ Xr ⊤ (γ - α) :=
  verifiesReachAvoid_iff.mpr
    (reachAvoidProb_top_ge_of_isTimeInvariantSOSCert_of_isCompact F μw P hmom hXs hXr hXr_Xs
      hX₀_ne hXr_sub hXu_sub hXsbar_sub hX₀_sub hcert hβ htend)
end TimeInvariantSOS

/-! ### Section 5.1.1: Computational complexity of SOS SDP relaxations -/

section ComputationalComplexity
/-- Number of `n`-variable monomials of total degree at most `d`, `b(d, n) = (n + d).choose d`. -/
@[nolint defsWithUnderscore]
def monomialCount (d n : ℕ) : ℕ := Nat.choose (n + d) d

theorem monomialCount_def : monomialCount = fun d n ↦ Nat.choose (n + d) d := by rfl

@[simp, grind =] theorem monomialCount_apply (d n : ℕ) :
    monomialCount d n = Nat.choose (n + d) d := by rfl

/-- The canonical bounded-degree exponent index `BoundedDegreeIndex (Fin n) d` has cardinality
`b(d, n) = (n + d).choose d`. -/
theorem card_boundedDegreeIndex_fin_eq_monomialCount (d n : ℕ) :
    Fintype.card (BoundedDegreeIndex (Fin n) d) = monomialCount d n := by
  rw [card_boundedDegreeIndex, Fintype.card_fin, Nat.add_comm d n, Nat.choose_symm_add,
    monomialCount_apply]

/-- An `n`-variable polynomial is a bounded-degree SOS of half-degree `d` iff it is represented
by a positive semidefinite Gram matrix of size `monomialCount d n × monomialCount d n`. -/
theorem isBoundedDegreeSOS_iff_gramMatrix_of_size {d n : ℕ} {p : MvPolynomial (Fin n) ℝ} :
    IsBoundedDegreeSOS d p ↔
      ∃ Q : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℝ,
        Q.PosSemidef ∧ gramPoly Q = p ∧
        Fintype.card (BoundedDegreeIndex (Fin n) d) = monomialCount d n := by
  rw [isBoundedDegreeSOS_iff_exists_posSemidef]
  exact ⟨fun ⟨Q, hQ, hp⟩ ↦ ⟨Q, hQ, hp, card_boundedDegreeIndex_fin_eq_monomialCount d n⟩,
    fun ⟨Q, hQ, hp, _⟩ ↦ ⟨Q, hQ, hp⟩⟩

/-- Symmetric Gram-matrix variable count `b(d, n) (b(d, n) + 1) / 2` is bounded above by
`b(d, n)^2` (hence `O(b(d, n)^2)`). -/
theorem symmGramVarCount_le_sq (d n : ℕ) :
    monomialCount d n * (monomialCount d n + 1) / 2 ≤ monomialCount d n ^ 2 := by
  have hpos : 1 ≤ monomialCount d n := by
    rw [monomialCount_apply]
    exact Nat.choose_pos (Nat.le_add_left d n)
  rw [sq, Nat.div_le_iff_le_mul_add_pred (by omega)]
  nlinarith

/-- Worst-case cubic SDP scaling factor comparing `(H + 1)` time-varying blocks of size
`b(d, n)` against a single time-invariant block of size `b(d, n)`. -/
theorem timeVarying_sdp_complexity_ratio (H d n : ℕ) :
    ((H + 1) * monomialCount d n) ^ 3 = (H + 1) ^ 3 * monomialCount d n ^ 3 :=
  mul_pow (H + 1) (monomialCount d n) 3
end ComputationalComplexity

end Papers.arxiv_2603_25816
end
