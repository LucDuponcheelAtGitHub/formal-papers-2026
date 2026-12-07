module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Xu, "Rate-Distortion Theory for
   Deductive Sources under Closure Fidelity", arXiv:2604.15698 (v4),
   https://arxiv.org/abs/2604.15698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15698.ConfusableCore

/-!
# Heterogeneous Restricted-Alphabet Extension

Formalization of Section VII.C, Appendix A.8, and Example 11.5 (Appendix C) of Jianfeng Xu,
*Rate-Distortion Theory for Deductive Sources under Closure Fidelity* (`arXiv:2604.15698v4`):

- **Heterogeneous restricted-alphabet extension** (Section VII.C, Appendix A.8):
  Definition 7.2 (`restrictedZeroDistortionSet`, `restrictedRateDistortion`,
  `restrictedRateDistortionEReal`), Remark 7.6
  (`restrictedRateDistortion_zero_of_atomCore_eq_empty`), Theorem 7.5
  (`restrictedRateDistortion_zero_eq`, `restrictedRateDistortion_infeasible_of_empty`,
  `restrictedRateDistortionEReal_zero_eq_top_of_empty`), and Corollary 7.2
  (`isCoreDisjoint_of_subset`, `restrictedRateDistortion_zero_eq_of_subset`,
  `restrictedRateDistortion_zero_eq_of_subset_of_isCoreDisjoint`).
- **Restricted-alphabet infeasibility example** (Appendix C, Example 11.5):
  `idClosure`, `atomCore_idClosure`, `exRestricted_core_and_representatives`,
  `exRestricted_infeasible`, `exRestricted_uniform_eq_top`.

## Main declarations

- `Papers.arxiv_2604_15698.restrictedZeroDistortionSet`,
  `Papers.arxiv_2604_15698.restrictedRateDistortion`,
  `Papers.arxiv_2604_15698.restrictedRateDistortionEReal`,
  `Papers.arxiv_2604_15698.restrictedRateDistortion_zero_of_atomCore_eq_empty`,
  `Papers.arxiv_2604_15698.restrictedRateDistortion_zero_eq`,
  `Papers.arxiv_2604_15698.restrictedRateDistortion_infeasible_of_empty`,
  `Papers.arxiv_2604_15698.restrictedRateDistortionEReal_zero_eq_top_of_empty`,
  `Papers.arxiv_2604_15698.isCoreDisjoint_of_subset`,
  `Papers.arxiv_2604_15698.restrictedRateDistortion_zero_eq_of_subset`,
  `Papers.arxiv_2604_15698.restrictedRateDistortion_zero_eq_of_subset_of_isCoreDisjoint`,
  `Papers.arxiv_2604_15698.idClosure`,
  `Papers.arxiv_2604_15698.exRestricted_core_and_representatives`,
  `Papers.arxiv_2604_15698.exRestricted_infeasible`,
  `Papers.arxiv_2604_15698.exRestricted_uniform_eq_top`.

## Source correspondence

- Section VII.C (`main.tex:2129-2252`), Appendix A.8 (`main.tex:3079-3185`), and
  Example 11.5 (Appendix C, `main.tex:3620-3648`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2604_15698

/-! ### Section VII.C & Appendix A.8: Heterogeneous Restricted-Alphabet Extension -/

section HeterogeneousExtension

variable {S : Type*} [DecidableEq S]

/-- Restricted-alphabet zero-distortion reconstruction set
`R_{\Cn}^{(V)}(s) := \{\hat s ∈ V : d_{\Cn}(s, \hat s \mid S_O) = 0\}`
(Theorem 7.5). -/
def restrictedZeroDistortionSet (Cn : ClosureOperator (Finset S))
    (S_O V : Finset S) (s : S) : Finset S :=
  zeroDistortionSet Cn S_O V s

theorem restrictedZeroDistortionSet_def (Cn : ClosureOperator (Finset S))
    (S_O V : Finset S) (s : S) :
    restrictedZeroDistortionSet Cn S_O V s = zeroDistortionSet Cn S_O V s := by
  unfold restrictedZeroDistortionSet; rfl

@[grind =]
theorem mem_restrictedZeroDistortionSet_iff {Cn : ClosureOperator (Finset S)}
    {S_O V : Finset S} {s s_hat : S} :
    s_hat ∈ restrictedZeroDistortionSet Cn S_O V s ↔
      s_hat ∈ V ∧ closureDistortion Cn S_O s s_hat = 0 := by
  rw [restrictedZeroDistortionSet_def, mem_zeroDistortionSet_iff]

/-- Monotonicity of `zeroDistortionSet` in the reconstruction alphabet: if `V ⊆ \hat S_O`, then
`R_{\Cn}^{(V)}(s) ⊆ R_{\Cn}(s)`. -/
theorem zeroDistortionSet_mono_right {Cn : ClosureOperator (Finset S)}
    {S_O V S_hat : Finset S} (hV : V ⊆ S_hat) (s : S) :
    zeroDistortionSet Cn S_O V s ⊆ zeroDistortionSet Cn S_O S_hat s :=
  fun _ h ↦ mem_zeroDistortionSet_iff.mpr
    ⟨hV (mem_zeroDistortionSet_iff.mp h).1, (mem_zeroDistortionSet_iff.mp h).2⟩

/-- Restricting the reconstruction alphabet `V ⊆ \hat S_O` preserves core disjointness
`IsCoreDisjoint` (Corollary 7.2). -/
theorem isCoreDisjoint_of_subset {Cn : ClosureOperator (Finset S)}
    {S_O V S_hat : Finset S} {order : List S} (hV : V ⊆ S_hat)
    (hdisj : IsCoreDisjoint Cn S_O S_hat order) :
    IsCoreDisjoint Cn S_O V order := by
  rw [isCoreDisjoint_iff] at hdisj ⊢
  exact fun a₁ ha₁ a₂ ha₂ hne ↦
    (hdisj a₁ ha₁ a₂ ha₂ hne).mono (zeroDistortionSet_mono_right hV _)
      (zeroDistortionSet_mono_right hV _)

variable [Fintype S]

/-- **Definition 7.2**: the restricted-alphabet semantic
rate–distortion function `R_{\mathrm{sem}}^{(V)}(D; d_{\Cn}, P_O)` where the receiver's
reconstruction alphabet is restricted to `V ⊆ \mathbb{S}_O`. -/
def restrictedRateDistortion (Cn : ClosureOperator (Finset S))
    (S_O V : Finset S) (P_O : PMF S) (D : ℝ) : ℝ :=
  semanticRateDistortion Cn S_O V P_O D

theorem restrictedRateDistortion_def (Cn : ClosureOperator (Finset S))
    (S_O V : Finset S) (P_O : PMF S) (D : ℝ) :
    restrictedRateDistortion Cn S_O V P_O D = semanticRateDistortion Cn S_O V P_O D := by
  unfold restrictedRateDistortion; rfl

/-- Extended-real (`EReal`) restricted-alphabet semantic rate–distortion function
`R_{\mathrm{sem}}^{(V)}(D; d_{\Cn}, P_O)`, taking the value `⊤` (`+∞`) when no test channel
supported on `V` achieves expected closure distortion `≤ D`. -/
def restrictedRateDistortionEReal (Cn : ClosureOperator (Finset S))
    (S_O V : Finset S) (P_O : PMF S) (D : ℝ) : EReal :=
  semanticRateDistortionEReal Cn S_O V P_O D

theorem restrictedRateDistortionEReal_def (Cn : ClosureOperator (Finset S))
    (S_O V : Finset S) (P_O : PMF S) (D : ℝ) :
    restrictedRateDistortionEReal Cn S_O V P_O D =
      semanticRateDistortionEReal Cn S_O V P_O D := by
  unfold restrictedRateDistortionEReal; rfl

/-- **Remark 7.6**: in the fully redundant case
`\Atom(S_O) = ∅` with `V ∩ \Cn(S_O) ≠ ∅`, a constant reconstruction to any
`\hat s^\star ∈ V ∩ \Cn(S_O)` achieves zero closure distortion, so
`R_{\mathrm{sem}}^{(V)}(0; d_{\Cn}, P_O) = 0`. -/
theorem restrictedRateDistortion_zero_of_atomCore_eq_empty
    {Cn : ClosureOperator (Finset S)} {S_O V : Finset S} {order : List S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hempty : atomCore Cn S_O order = ∅)
    (hinter : (V ∩ Cn S_O).Nonempty) :
    restrictedRateDistortion Cn S_O V P_O 0 = 0 := by
  rw [restrictedRateDistortion_def]
  have hmass0 : sourceMass P_O (atomCore Cn S_O order) = 0 := by
    rw [hempty, sourceMass_def, sum_empty]
  exact semanticRateDistortion_zero_of_sourceMass_eq_zero hsupp hmass0 hinter

/-- **Theorem 7.5 (Exact zero-distortion rate under heterogeneous reconstruction alphabet)**:
let `(S_O, P_O)` have nonempty core
`A = \Atom(S_O)` and let `V` be a restricted reconstruction alphabet satisfying:
- `(H1)` `HasCoreCoverage Cn S_O V order` (`R_{\Cn}^{(V)}(a) ≠ ∅` for every `a ∈ A`), and
- `(H2)` `IsCoreDisjoint Cn S_O V order` (`R_{\Cn}^{(V)}(a₁) ∩ R_{\Cn}^{(V)}(a₂) = ∅` for
  `a₁ ≠ a₂` in `A`).
Then `R_{\mathrm{sem}}^{(V)}(0; d_{\Cn}, P_O) = P_A H(\pi_A)`. -/
theorem restrictedRateDistortion_zero_eq
    {Cn : ClosureOperator (Finset S)} {S_O V : Finset S} {order : List S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hA_ne : (atomCore Cn S_O order).Nonempty)
    (hcov : HasCoreCoverage Cn S_O V order)
    (hdisj : IsCoreDisjoint Cn S_O V order) :
    restrictedRateDistortion Cn S_O V P_O 0 =
      sourceMass P_O (atomCore Cn S_O order) *
        pmfEntropyBase 2 (condPMF P_O (atomCore Cn S_O order)) := by
  rw [restrictedRateDistortion_def,
    semanticRateDistortion_zero_eq_hypergraphEntropy hsupp
      (hcov.hasSourceCoreCoverage hA_ne P_O)]
  rcases eq_or_lt_of_le (sourceMass_nonneg P_O (atomCore Cn S_O order)) with h0 | hPA
  · rw [← h0, zero_mul, zero_mul]
  · rw [hypergraphEntropy_eq_pmfEntropyBase_of_isCoreDisjoint hPA hcov hdisj]

/-- **Theorem 7.5 (Infeasibility converse — empty feasible test-channel set)**: if there exists
`a ∈ \Atom(S_O)` with `P_O(a) > 0`
and `R_{\Cn}^{(V)}(a) = ∅`, then the zero-distortion feasible test-channel set supported on `V`
is empty. -/
theorem restrictedRateDistortion_infeasible_of_empty
    {Cn : ClosureOperator (Finset S)} {S_O V : Finset S} {order : List S} {P_O : PMF S}
    (hex : ∃ a ∈ atomCore Cn S_O order,
      P_O a ≠ 0 ∧ restrictedZeroDistortionSet Cn S_O V a = ∅) :
    feasibleTestChannels V (closureDistortion Cn S_O) P_O 0 = ∅ := by
  rcases hex with ⟨_, _, ha0, hempty⟩
  rw [restrictedZeroDistortionSet_def] at hempty
  exact feasibleTestChannels_zero_eq_empty_of_zeroDistortionSet_eq_empty ha0 hempty

/-- **Theorem 7.5 (Infeasibility converse — infinite zero-distortion rate)**: if there exists `a
∈ \Atom(S_O)` with `P_O(a) > 0`
and `R_{\Cn}^{(V)}(a) = ∅`, then `R_{\mathrm{sem}}^{(V)}(0; d_{\Cn}, P_O) = +∞` (`⊤ : EReal`).
-/
theorem restrictedRateDistortionEReal_zero_eq_top_of_empty
    {Cn : ClosureOperator (Finset S)} {S_O V : Finset S} {order : List S} {P_O : PMF S}
    (hex : ∃ a ∈ atomCore Cn S_O order,
      P_O a ≠ 0 ∧ restrictedZeroDistortionSet Cn S_O V a = ∅) :
    restrictedRateDistortionEReal Cn S_O V P_O 0 = ⊤ := by
  rcases hex with ⟨_, _, ha0, hempty⟩
  rw [restrictedRateDistortionEReal_def]
  rw [restrictedZeroDistortionSet_def] at hempty
  exact semanticRateDistortionEReal_zero_eq_top_of_empty ha0 hempty

/-- **Corollary 7.2**: if `\Atom(S_O) ⊆ V`,
`(\Atom(S_O)).Nonempty`, and `IsCoreDisjoint Cn S_O V order` holds, then
`R_{\mathrm{sem}}^{(V)}(0; d_{\Cn}, P_O) = P_A H(\pi_A)`. -/
theorem restrictedRateDistortion_zero_eq_of_subset
    {Cn : ClosureOperator (Finset S)} {S_O V : Finset S} {order : List S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hA_ne : (atomCore Cn S_O order).Nonempty)
    (hA_sub : atomCore Cn S_O order ⊆ V)
    (hdisj : IsCoreDisjoint Cn S_O V order) :
    restrictedRateDistortion Cn S_O V P_O 0 =
      sourceMass P_O (atomCore Cn S_O order) *
        pmfEntropyBase 2 (condPMF P_O (atomCore Cn S_O order)) :=
  restrictedRateDistortion_zero_eq hsupp hA_ne (hasCoreCoverage_of_subset hA_sub) hdisj

/-- **Corollary 7.2 (Inherited core disjointness from ambient reconstruction alphabet)**: if
`\Atom(S_O) ⊆ V ⊆ \hat S_O`,
`(\Atom(S_O)).Nonempty`, and `IsCoreDisjoint Cn S_O S_hat order` holds on the ambient alphabet
`\hat S_O`, then `R_{\mathrm{sem}}^{(V)}(0; d_{\Cn}, P_O) = P_A H(\pi_A)`. -/
theorem restrictedRateDistortion_zero_eq_of_subset_of_isCoreDisjoint
    {Cn : ClosureOperator (Finset S)} {S_O V S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hA_ne : (atomCore Cn S_O order).Nonempty)
    (hA_sub : atomCore Cn S_O order ⊆ V)
    (hV : V ⊆ S_hat)
    (hdisj : IsCoreDisjoint Cn S_O S_hat order) :
    restrictedRateDistortion Cn S_O V P_O 0 =
      sourceMass P_O (atomCore Cn S_O order) *
        pmfEntropyBase 2 (condPMF P_O (atomCore Cn S_O order)) :=
  restrictedRateDistortion_zero_eq_of_subset hsupp hA_ne hA_sub (isCoreDisjoint_of_subset hV hdisj)

end HeterogeneousExtension

/-! ### Appendix C: Example 11.5 — Restricted alphabet impossibility -/

section RestrictedAlphabetExample

/-- The identity closure operator `\Cn(\Gamma) = \Gamma` representing a proof system with no
nontrivial derivation rules (**Example 11.5**, Appendix C). -/
@[expose] def idClosure (S : Type*) : ClosureOperator (Finset S) where
  toFun := id
  monotone' _ _ h := h
  le_closure' _ := Subset.rfl
  idempotent' _ := rfl

@[simp, grind =]
theorem idClosure_apply {S : Type*} (Γ : Finset S) : idClosure S Γ = Γ := by
  unfold idClosure; rfl

@[simp, grind =]
theorem essentialSet_idClosure {S : Type*} [DecidableEq S] (S_O : Finset S) :
    essentialSet (idClosure S) S_O = S_O := by
  ext s; simp [mem_essentialSet_iff]

@[simp, grind =]
theorem deletionStep_idClosure {S : Type*} [DecidableEq S] (B : Finset S) (s : S) :
    deletionStep (idClosure S) B s = B := by
  simp [deletionStep_def]

@[simp, grind =]
theorem atomCore_idClosure {S : Type*} [DecidableEq S] (S_O : Finset S) (order : List S) :
    atomCore (idClosure S) S_O order = S_O := by
  suffices ∀ (l : List S) (B : Finset S), atomScan (idClosure S) B l = B from
    this order S_O
  intro l
  induction l with
  | nil => intro B; rfl
  | cons s tl ih => intro B; rw [atomScan_cons, deletionStep_idClosure, ih]

/-- **Example 11.5** (Appendix C): for `S_O = {a, b} = {0, 1}` on
`Fin 2` under `idClosure (Fin 2)` and restricted alphabet `V = {0}`, `\Atom(S_O) = {0, 1}`,
`R_{\Cn}^{(V)}(0) = {0}`, and `R_{\Cn}^{(V)}(1) = ∅`. -/
theorem exRestricted_core_and_representatives :
    let S_O : Finset (Fin 2) := {0, 1}
    let V : Finset (Fin 2) := {0}
    atomCore (idClosure (Fin 2)) S_O [0, 1] = {0, 1} ∧
      restrictedZeroDistortionSet (idClosure (Fin 2)) S_O V 0 = {0} ∧
      restrictedZeroDistortionSet (idClosure (Fin 2)) S_O V 1 = ∅ := by
  refine ⟨by decide, ?_, ?_⟩
  · ext x
    simp only [mem_restrictedZeroDistortionSet_iff, closureDistortion_eq_zero_iff]
    revert x; decide
  · ext x
    simp only [mem_restrictedZeroDistortionSet_iff, closureDistortion_eq_zero_iff]
    revert x; decide

/-- **Example 11.5** (Appendix C): for any source distribution
`P_O : PMF (Fin 2)` assigning positive mass to `b = 1`, zero closure distortion is impossible on
the restricted alphabet `V = {0}` and `R_{\mathrm{sem}}^{(V)}(0) = +∞` (`⊤ : EReal`). -/
theorem exRestricted_infeasible {P_O : PMF (Fin 2)} (h1 : P_O 1 ≠ 0) :
    feasibleTestChannels ({0} : Finset (Fin 2))
      (closureDistortion (idClosure (Fin 2)) {0, 1}) P_O 0 = ∅ ∧
      restrictedRateDistortionEReal (idClosure (Fin 2)) {0, 1} {0} P_O 0 = ⊤ := by
  have ha : (1 : Fin 2) ∈ atomCore (idClosure (Fin 2)) {0, 1} [0, 1] := by decide
  have hempty : restrictedZeroDistortionSet (idClosure (Fin 2)) {0, 1} {0} 1 = ∅ :=
    exRestricted_core_and_representatives.2.2
  exact ⟨restrictedRateDistortion_infeasible_of_empty ⟨1, ha, h1, hempty⟩,
    restrictedRateDistortionEReal_zero_eq_top_of_empty ⟨1, ha, h1, hempty⟩⟩

/-- **Example 11.5** (Appendix C) evaluated on the uniform source
over `S_O = {0, 1}`: `R_{\mathrm{sem}}^{(V)}(0) = +∞` (`⊤ : EReal`). -/
theorem exRestricted_uniform_eq_top :
    let S_O : Finset (Fin 2) := {0, 1}
    let hS_O : S_O.Nonempty := ⟨0, by decide⟩
    restrictedRateDistortionEReal (idClosure (Fin 2)) S_O {0}
      (uniformOnFinset S_O hS_O) 0 = ⊤ := by
  intro S_O hS_O
  have h1 : uniformOnFinset S_O hS_O 1 ≠ 0 :=
    ((uniformOnFinset S_O hS_O).mem_support_iff 1).mp
      (by rw [support_uniformOnFinset]; decide)
  exact (exRestricted_infeasible h1).2

end RestrictedAlphabetExample

end Papers.arxiv_2604_15698

end
