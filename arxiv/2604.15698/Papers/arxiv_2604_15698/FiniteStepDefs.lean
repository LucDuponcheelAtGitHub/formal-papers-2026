module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Xu, "Rate-Distortion Theory for
   Deductive Sources under Closure Fidelity", arXiv:2604.15698 (v1),
   https://arxiv.org/abs/2604.15698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15698.DeductiveSource

/-!
# Finite-Step Deduction, Derivation Depth, and Depth-Constrained Distortion

Formalization of Sections VI.A and VI.B (distortion foundations) of Jianfeng Xu,
*Rate-Distortion Theory for Deductive Sources under Closure Fidelity* (`arXiv:2604.15698v1`):

- **Finite-step deduction and derivation depth** (Section VI.A):
  `FiniteStepClosure`, `stepClosure`, `derivationDepth` (`derivationDepth_eq_top_iff`,
  `derivationDepth_le_coe_iff`, `derivationDepth_eq_zero_iff`), `IsOrderRobustCore`,
  `maxDerivationDepth`, `subset_stepClosure_maxDerivationDepth_atomCore`.
- **Depth-constrained closure distortion and fidelity** (Section VI.B):
  `deltaClosureDistortion`, `deltaClosureFidelity`, `deltaClosureDistortion_self`,
  `deltaClosureDistortion_eq_zero_iff`, `deltaClosureDistortion_antitone`,
  `deltaClosureDistortion_zero_eq_hammingDistortion`,
  `deltaClosureDistortion_eq_zero_iff_closureDistortion_eq_zero`.

## Main declarations

- `Papers.arxiv_2604_15698.FiniteStepClosure`,
  `Papers.arxiv_2604_15698.stepClosure`,
  `Papers.arxiv_2604_15698.derivationDepth`,
  `Papers.arxiv_2604_15698.IsOrderRobustCore`,
  `Papers.arxiv_2604_15698.maxDerivationDepth`,
  `Papers.arxiv_2604_15698.deltaClosureDistortion`,
  `Papers.arxiv_2604_15698.deltaClosureFidelity`,
  `Papers.arxiv_2604_15698.deltaClosureDistortion_zero_eq_hammingDistortion`,
  `Papers.arxiv_2604_15698.deltaClosureDistortion_eq_zero_iff_closureDistortion_eq_zero`.

## Source correspondence

- Sections VI.A–VI.B (`main.tex:1241-1356`) and Remark 6.2 (`main.tex:1340-1356`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2604_15698

/-! ### Section VI.A: Finite-step deduction and derivation depth -/

section FiniteStepDeduction

/-- Finite-step deductive closure dynamics bundling a deductive closure operator `Cn` on finite
statement sets with an extensive, monotone one-step immediate-consequence operator `step` whose
iterates stabilize in finitely many steps to `Cn`. -/
@[ext]
structure FiniteStepClosure (S : Type*) [DecidableEq S] where
  /-- Underlying deductive closure operator on finite subsets of `S`. -/
  Cn : ClosureOperator (Finset S)
  /-- One-step immediate-consequence operator on finite subsets of `S`. -/
  step : Finset S → Finset S
  /-- Extensivity (inflationarity) of the one-step operator: `Γ ⊆ step Γ`. -/
  le_step : ∀ Γ, Γ ⊆ step Γ
  /-- Monotonicity of the one-step operator: `Γ₁ ⊆ Γ₂ → step Γ₁ ⊆ step Γ₂`. -/
  step_monotone : Monotone step
  /-- Soundness of the one-step operator with respect to deductive closure: `step Γ ⊆ Cn Γ`. -/
  step_le_closure : ∀ Γ, step Γ ⊆ Cn Γ
  /-- Finite-step stabilization of the iterates of `step` to the full closure `Cn Γ`. -/
  exists_iterate_eq_closure : ∀ Γ, ∃ k : ℕ, step^[k] Γ = Cn Γ

variable {S : Type*} [DecidableEq S]

/-- The `k`-step bounded deductive closure obtained by iterating `F.step` `k` times on `Γ`. -/
@[expose] def stepClosure (F : FiniteStepClosure S) (k : ℕ) (Γ : Finset S) : Finset S :=
  F.step^[k] Γ

theorem stepClosure_def (F : FiniteStepClosure S) (k : ℕ) (Γ : Finset S) :
    stepClosure F k Γ = F.step^[k] Γ := by
  unfold stepClosure; rfl

@[simp, grind =]
theorem stepClosure_zero (F : FiniteStepClosure S) (Γ : Finset S) :
    stepClosure F 0 Γ = Γ := by
  rw [stepClosure_def]; rfl

@[simp, grind =]
theorem stepClosure_one (F : FiniteStepClosure S) (Γ : Finset S) :
    stepClosure F 1 Γ = F.step Γ := by
  rw [stepClosure_def]; rfl

theorem stepClosure_succ (F : FiniteStepClosure S) (k : ℕ) (Γ : Finset S) :
    stepClosure F (k + 1) Γ = F.step (stepClosure F k Γ) :=
  Function.iterate_succ_apply' F.step k Γ

theorem stepClosure_succ' (F : FiniteStepClosure S) (k : ℕ) (Γ : Finset S) :
    stepClosure F (k + 1) Γ = stepClosure F k (F.step Γ) :=
  Function.iterate_succ_apply F.step k Γ

theorem stepClosure_add (F : FiniteStepClosure S) (m k : ℕ) (Γ : Finset S) :
    stepClosure F (m + k) Γ = stepClosure F m (stepClosure F k Γ) :=
  Function.iterate_add_apply F.step m k Γ

theorem le_stepClosure_succ (F : FiniteStepClosure S) (k : ℕ) (Γ : Finset S) :
    stepClosure F k Γ ⊆ stepClosure F (k + 1) Γ := by
  rw [stepClosure_succ]
  exact F.le_step (stepClosure F k Γ)

theorem le_stepClosure (F : FiniteStepClosure S) (k : ℕ) (Γ : Finset S) :
    Γ ⊆ stepClosure F k Γ := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact ih.trans (le_stepClosure_succ F k Γ)

theorem stepClosure_monotone_left (F : FiniteStepClosure S) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (Γ : Finset S) : stepClosure F k₁ Γ ⊆ stepClosure F k₂ Γ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, stepClosure_add]
  exact le_stepClosure F d (stepClosure F k₁ Γ)

theorem stepClosure_monotone_right (F : FiniteStepClosure S) (k : ℕ) {Γ₁ Γ₂ : Finset S}
    (hΓ : Γ₁ ⊆ Γ₂) : stepClosure F k Γ₁ ⊆ stepClosure F k Γ₂ := by
  induction k with
  | zero => exact hΓ
  | succ k ih =>
    rw [stepClosure_succ, stepClosure_succ]
    exact F.step_monotone ih

theorem stepClosure_le_closure (F : FiniteStepClosure S) (k : ℕ) (Γ : Finset S) :
    stepClosure F k Γ ⊆ F.Cn Γ := by
  induction k with
  | zero => exact F.Cn.le_closure Γ
  | succ k ih =>
    rw [stepClosure_succ]
    exact (F.step_monotone ih).trans
      ((F.step_le_closure (F.Cn Γ)).trans_eq (F.Cn.idempotent Γ))

@[simp, grind =]
theorem step_closure_eq (F : FiniteStepClosure S) (Γ : Finset S) :
    F.step (F.Cn Γ) = F.Cn Γ :=
  Subset.antisymm ((F.step_le_closure (F.Cn Γ)).trans_eq (F.Cn.idempotent Γ))
    (F.le_step (F.Cn Γ))

@[simp, grind =]
theorem stepClosure_closure_eq (F : FiniteStepClosure S) (k : ℕ) (Γ : Finset S) :
    stepClosure F k (F.Cn Γ) = F.Cn Γ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [stepClosure_succ, ih, step_closure_eq]

/-- Once `stepClosure F k Γ` reaches `F.Cn Γ`, all subsequent iterates `m ≥ k` remain equal to
`F.Cn Γ`. -/
theorem stepClosure_idem_of_eq_closure (F : FiniteStepClosure S) {k m : ℕ} {Γ : Finset S}
    (h : stepClosure F k Γ = F.Cn Γ) (hm : k ≤ m) :
    stepClosure F m Γ = F.Cn Γ :=
  Subset.antisymm (stepClosure_le_closure F m Γ)
    (h ▸ stepClosure_monotone_left F hm Γ)

/-- A statement `s` belongs to `F.Cn Γ` if and only if it belongs to `stepClosure F k Γ` for some
finite step budget `k : ℕ`. -/
theorem mem_closure_iff_exists_mem_stepClosure (F : FiniteStepClosure S) (Γ : Finset S) (s : S) :
    s ∈ F.Cn Γ ↔ ∃ k : ℕ, s ∈ stepClosure F k Γ := by
  refine ⟨fun hs ↦ ?_, fun ⟨k, hk⟩ ↦ stepClosure_le_closure F k Γ hk⟩
  obtain ⟨k, hk⟩ := F.exists_iterate_eq_closure Γ
  exact ⟨k, by rwa [stepClosure_def, hk]⟩

/-- Derivation depth of a statement `s` from a premise set `Γ`, equal to the minimum `k : ℕ` such
that `s ∈ stepClosure F k Γ`, or `⊤` (`∞`) when `s ∉ F.Cn Γ`. -/
def derivationDepth (F : FiniteStepClosure S) (Γ : Finset S) (s : S) : ℕ∞ :=
  if hs : s ∈ F.Cn Γ then
    (Nat.find ((mem_closure_iff_exists_mem_stepClosure F Γ s).mp hs) : ℕ∞)
  else ⊤

theorem derivationDepth_def (F : FiniteStepClosure S) (Γ : Finset S) (s : S) :
    derivationDepth F Γ s =
      if hs : s ∈ F.Cn Γ then
        (Nat.find ((mem_closure_iff_exists_mem_stepClosure F Γ s).mp hs) : ℕ∞)
      else ⊤ := by
  cases F; unfold derivationDepth; rfl

@[simp, grind =]
theorem derivationDepth_eq_top_iff (F : FiniteStepClosure S) (Γ : Finset S) (s : S) :
    derivationDepth F Γ s = ⊤ ↔ s ∉ F.Cn Γ := by
  rw [derivationDepth_def (F := F)]
  split_ifs with hs <;> simp [hs]

theorem derivationDepth_ne_top_iff (F : FiniteStepClosure S) (Γ : Finset S) (s : S) :
    derivationDepth F Γ s ≠ ⊤ ↔ s ∈ F.Cn Γ := by
  rw [ne_eq, derivationDepth_eq_top_iff (F := F), not_not]

@[simp, grind =]
theorem derivationDepth_le_coe_iff (F : FiniteStepClosure S) (Γ : Finset S) (s : S) (k : ℕ) :
    derivationDepth F Γ s ≤ (k : ℕ∞) ↔ s ∈ stepClosure F k Γ := by
  rw [derivationDepth_def]
  split_ifs with hs
  · rw [Nat.cast_le]
    have hex := (mem_closure_iff_exists_mem_stepClosure F Γ s).mp hs
    exact ⟨fun hle ↦ stepClosure_monotone_left F hle Γ (Nat.find_spec hex),
      fun hk ↦ Nat.find_min' hex hk⟩
  · exact ⟨fun htop ↦ False.elim (WithTop.coe_ne_top (top_le_iff.mp htop)),
      fun hk ↦ False.elim (hs (stepClosure_le_closure F k Γ hk))⟩

@[simp, grind =]
theorem derivationDepth_eq_zero_iff (F : FiniteStepClosure S) (Γ : Finset S) (s : S) :
    derivationDepth F Γ s = 0 ↔ s ∈ Γ := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, derivationDepth_le_coe_iff, stepClosure_zero]

/-- Order-invariance predicate stating that the deletion core `atomCore Cn S_O order` is
independent of the chosen canonical scan order `order`. -/
def IsOrderRobustCore (Cn : ClosureOperator (Finset S)) (S_O : Finset S) : Prop :=
  ∀ order₁ order₂ : List S,
    IsCanonicalOrder S_O order₁ → IsCanonicalOrder S_O order₂ →
      atomCore Cn S_O order₁ = atomCore Cn S_O order₂

theorem isOrderRobustCore_def (Cn : ClosureOperator (Finset S)) (S_O : Finset S) :
    IsOrderRobustCore Cn S_O =
      (∀ order₁ order₂ : List S,
        IsCanonicalOrder S_O order₁ → IsCanonicalOrder S_O order₂ →
          atomCore Cn S_O order₁ = atomCore Cn S_O order₂) := by
  unfold IsOrderRobustCore; rfl

/-- When the essential set generates the full closure of `S_O`, the irredundant core is
order-robust. -/
theorem isOrderRobustCore_of_closure_essentialSet_eq {Cn : ClosureOperator (Finset S)}
    {S_O : Finset S} (hgen : Cn (essentialSet Cn S_O) = Cn S_O) :
    IsOrderRobustCore Cn S_O := by
  intro order₁ order₂ h₁ h₂
  rw [atomCore_eq_essentialSet_of_closure_eq (subset_toFinset_of_isCanonicalOrder h₁) hgen,
    atomCore_eq_essentialSet_of_closure_eq (subset_toFinset_of_isCanonicalOrder h₂) hgen]

/-- Maximum intrinsic derivation depth `\mathsf{D_d} := \max_{q ∈ S_O} \Dd(q \mid \Atom(S_O))`
(Definition 6.2), with the empty-set convention `\max \varnothing = 0`. -/
def maxDerivationDepth (F : FiniteStepClosure S) (S_O : Finset S) (order : List S) : ℕ :=
  S_O.sup fun q ↦ (derivationDepth F (atomCore F.Cn S_O order) q).toNat

theorem maxDerivationDepth_def (F : FiniteStepClosure S) (S_O : Finset S) (order : List S) :
    maxDerivationDepth F S_O order =
      S_O.sup fun q ↦ (derivationDepth F (atomCore F.Cn S_O order) q).toNat := by
  cases F; unfold maxDerivationDepth; rfl

theorem maxDerivationDepth_eq_zero_of_empty (F : FiniteStepClosure S) (order : List S) :
    maxDerivationDepth F ∅ order = 0 := by
  rw [maxDerivationDepth_def (F := F), Finset.sup_empty, bot_eq_zero]

theorem derivationDepth_atomCore_ne_top_of_mem (F : FiniteStepClosure S) {S_O : Finset S}
    (order : List S) {q : S} (hq : q ∈ S_O) :
    derivationDepth F (atomCore F.Cn S_O order) q ≠ ⊤ := by
  rw [derivationDepth_ne_top_iff, atomCore_closure_eq]
  exact F.Cn.le_closure S_O hq

theorem derivationDepth_le_maxDerivationDepth_of_mem (F : FiniteStepClosure S)
    {S_O : Finset S} (order : List S) {q : S} (hq : q ∈ S_O) :
    derivationDepth F (atomCore F.Cn S_O order) q ≤ (maxDerivationDepth F S_O order : ℕ∞) := by
  rw [← ENat.natCast_toNat (derivationDepth_atomCore_ne_top_of_mem F order hq), Nat.cast_le,
    maxDerivationDepth_def]
  exact Finset.le_sup (f := fun s ↦ (derivationDepth F (atomCore F.Cn S_O order) s).toNat) hq

@[simp]
theorem subset_stepClosure_maxDerivationDepth_atomCore (F : FiniteStepClosure S)
    (S_O : Finset S) (order : List S) :
    S_O ⊆ stepClosure F (maxDerivationDepth F S_O order) (atomCore F.Cn S_O order) :=
  fun _ hq ↦ (derivationDepth_le_coe_iff F _ _ _).mp
    (derivationDepth_le_maxDerivationDepth_of_mem F order hq)

theorem subset_stepClosure_atomCore_of_ge (F : FiniteStepClosure S) {S_O : Finset S}
    {order : List S} {k : ℕ} (hk : maxDerivationDepth F S_O order ≤ k) :
    S_O ⊆ stepClosure F k (atomCore F.Cn S_O order) :=
  (subset_stepClosure_maxDerivationDepth_atomCore F S_O order).trans
    (stepClosure_monotone_left F hk _)

theorem maxDerivationDepth_le_iff (F : FiniteStepClosure S) (S_O : Finset S) (order : List S)
    (k : ℕ) :
    maxDerivationDepth F S_O order ≤ k ↔
      S_O ⊆ stepClosure F k (atomCore F.Cn S_O order) :=
  ⟨subset_stepClosure_atomCore_of_ge F, fun hsub ↦ by
    rw [maxDerivationDepth_def]
    exact Finset.sup_le fun q hq ↦ by
      have hle := (derivationDepth_le_coe_iff F (atomCore F.Cn S_O order) q k).mpr (hsub hq)
      rwa [← ENat.natCast_toNat (derivationDepth_atomCore_ne_top_of_mem F order hq),
        Nat.cast_le] at hle⟩

end FiniteStepDeduction

/-! ### Section VI.B: Depth-constrained fidelity and closure distortion -/

section DepthConstrainedFidelity

variable {S : Type*} [DecidableEq S]

/-- Binary `Δ`-step closure distortion `d_{\Cn}^Δ(s_o, s_hat | S_O)`, equal to `0` if the entire
knowledge base `S_O` is recovered within `Δ` steps of `F.step` after replacing `s_o` by `s_hat`,
and `1` otherwise. -/
def deltaClosureDistortion (F : FiniteStepClosure S) (Δ : ℕ) (S_O : Finset S)
    (s_o s_hat : S) : ℝ :=
  if S_O ⊆ stepClosure F Δ (insert s_hat (S_O.erase s_o)) then 0 else 1

theorem deltaClosureDistortion_def (F : FiniteStepClosure S) (Δ : ℕ) (S_O : Finset S)
    (s_o s_hat : S) :
    deltaClosureDistortion F Δ S_O s_o s_hat =
      if S_O ⊆ stepClosure F Δ (insert s_hat (S_O.erase s_o)) then 0 else 1 := by
  cases F; unfold deltaClosureDistortion; rfl

/-- Binary `Δ`-step recovery fidelity `1 - deltaClosureDistortion F Δ S_O s_o s_hat`. -/
def deltaClosureFidelity (F : FiniteStepClosure S) (Δ : ℕ) (S_O : Finset S)
    (s_o s_hat : S) : ℝ :=
  1 - deltaClosureDistortion F Δ S_O s_o s_hat

theorem deltaClosureFidelity_def (F : FiniteStepClosure S) (Δ : ℕ) (S_O : Finset S)
    (s_o s_hat : S) :
    deltaClosureFidelity F Δ S_O s_o s_hat =
      1 - deltaClosureDistortion F Δ S_O s_o s_hat := by
  cases F; unfold deltaClosureFidelity; rfl

theorem deltaClosureDistortion_nonneg (F : FiniteStepClosure S) (Δ : ℕ) (S_O : Finset S)
    (s_o s_hat : S) : 0 ≤ deltaClosureDistortion F Δ S_O s_o s_hat := by
  rw [deltaClosureDistortion_def (F := F)]; split_ifs <;> positivity

theorem deltaClosureDistortion_le_one (F : FiniteStepClosure S) (Δ : ℕ) (S_O : Finset S)
    (s_o s_hat : S) : deltaClosureDistortion F Δ S_O s_o s_hat ≤ 1 := by
  rw [deltaClosureDistortion_def (F := F)]; split_ifs <;> linarith

@[simp, grind =]
theorem deltaClosureDistortion_self (F : FiniteStepClosure S) (Δ : ℕ) (S_O : Finset S) (s : S) :
    deltaClosureDistortion F Δ S_O s s = 0 := by
  have hins : S_O ⊆ insert s (S_O.erase s) := fun x hx ↦ by
    by_cases hxs : x = s
    · exact hxs ▸ mem_insert_self s (S_O.erase s)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨hxs, hx⟩)
  have hsub : S_O ⊆ stepClosure F Δ (insert s (S_O.erase s)) :=
    hins.trans (le_stepClosure F Δ _)
  rw [deltaClosureDistortion_def]
  split_ifs
  rfl

@[simp, grind =]
theorem deltaClosureDistortion_eq_zero_iff (F : FiniteStepClosure S) (Δ : ℕ) (S_O : Finset S)
    (s_o s_hat : S) :
    deltaClosureDistortion F Δ S_O s_o s_hat = 0 ↔
      S_O ⊆ stepClosure F Δ (insert s_hat (S_O.erase s_o)) := by
  rw [deltaClosureDistortion_def (F := F)]
  split_ifs with h <;> simp [h]

theorem deltaClosureDistortion_eq_one_iff (F : FiniteStepClosure S) (Δ : ℕ) (S_O : Finset S)
    (s_o s_hat : S) :
    deltaClosureDistortion F Δ S_O s_o s_hat = 1 ↔
      ¬S_O ⊆ stepClosure F Δ (insert s_hat (S_O.erase s_o)) := by
  rw [deltaClosureDistortion_def (F := F)]
  split_ifs with h <;> simp [h]

/-- Increasing the inference depth budget `Δ` monotonically decreases `deltaClosureDistortion`. -/
theorem deltaClosureDistortion_antitone (F : FiniteStepClosure S) (S_O : Finset S)
    (s_o s_hat : S) :
    Antitone (fun Δ ↦ deltaClosureDistortion F Δ S_O s_o s_hat) := by
  intro Δ₁ Δ₂ hΔ
  dsimp only
  rw [deltaClosureDistortion_def, deltaClosureDistortion_def]
  split_ifs with h₂ h₁ h₁
  · exact le_rfl
  · exact zero_le_one
  · exact False.elim (h₂ (h₁.trans (stepClosure_monotone_left F hΔ _)))
  · exact le_rfl

/-- At inference depth `Δ = 0`, for any stored statement `s_o ∈ S_O`, `deltaClosureDistortion`
coincides with classical symbolwise `hammingDistortion`. -/
theorem deltaClosureDistortion_zero_eq_hammingDistortion (F : FiniteStepClosure S)
    {S_O : Finset S} {s_o : S} (hs_o : s_o ∈ S_O) (s_hat : S) :
    deltaClosureDistortion F 0 S_O s_o s_hat = hammingDistortion s_o s_hat := by
  rw [deltaClosureDistortion_def, stepClosure_zero, hammingDistortion_def]
  by_cases heq : s_o = s_hat
  · subst heq
    simp [insert_erase hs_o]
  · have hnot : ¬S_O ⊆ insert s_hat (S_O.erase s_o) := fun hsub ↦ by
      rcases mem_insert.mp (hsub hs_o) with h1 | h2
      · exact heq h1
      · exact notMem_erase s_o S_O h2
    simp [heq, hnot]

theorem deltaClosureDistortion_zero_eq_zero_iff (F : FiniteStepClosure S)
    {S_O : Finset S} {s_o : S} (hs_o : s_o ∈ S_O) (s_hat : S) :
    deltaClosureDistortion F 0 S_O s_o s_hat = 0 ↔ s_o = s_hat := by
  rw [deltaClosureDistortion_zero_eq_hammingDistortion F hs_o, hammingDistortion_eq_zero_iff]

/-- When `stepClosure F Δ (insert s_hat (S_O.erase s_o)) = F.Cn (insert s_hat (S_O.erase s_o))`,
`s_o ∈ S_O`, and `s_hat ∈ F.Cn S_O`, zero `Δ`-step distortion coincides with zero unconstrained
closure distortion. -/
theorem deltaClosureDistortion_eq_zero_iff_closureDistortion_eq_zero (F : FiniteStepClosure S)
    {Δ : ℕ} {S_O : Finset S} {s_o s_hat : S} (hs_o : s_o ∈ S_O) (hs_hat : s_hat ∈ F.Cn S_O)
    (hstab : stepClosure F Δ (insert s_hat (S_O.erase s_o)) =
      F.Cn (insert s_hat (S_O.erase s_o))) :
    deltaClosureDistortion F Δ S_O s_o s_hat = 0 ↔
      closureDistortion F.Cn S_O s_o s_hat = 0 := by
  rw [deltaClosureDistortion_eq_zero_iff, hstab, closureDistortion_eq_zero_iff_of_mem F.Cn hs_o]
  refine ⟨fun hsub ↦ Subset.antisymm ?_
    ((F.Cn.monotone hsub).trans_eq (F.Cn.idempotent _)),
    fun heq ↦ (F.Cn.le_closure S_O).trans_eq heq.symm⟩
  have hins : insert s_hat (S_O.erase s_o) ⊆ F.Cn S_O := fun x hx ↦ by
    rcases mem_insert.mp hx with rfl | hx'
    · exact hs_hat
    · exact F.Cn.le_closure S_O (erase_subset s_o S_O hx')
  exact (F.Cn.monotone hins).trans_eq (F.Cn.idempotent S_O)

end DepthConstrainedFidelity

end Papers.arxiv_2604_15698

end
