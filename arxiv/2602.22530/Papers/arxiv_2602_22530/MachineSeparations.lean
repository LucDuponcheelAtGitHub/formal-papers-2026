module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Stephen Fiske, "Dynamic Level
   Sets", arXiv:2602.22530 (v2), https://arxiv.org/abs/2602.22530. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.TuringMachine.ProbabilisticComputability
public import PaperLib.InformationTheory.Entropy.PerfectSecrecy
public import Papers.arxiv_2602_22530.MinskySelfModifiable

/-!
# Dynamical Separations, PTM Escape, and Shannon Perfect Secrecy (Sections 4 & 6–8)

This module proves the dynamical-system comparison theorems, de Leeuw–Moore–Shannon–Shapiro
probabilistic Turing machine escape results, and Shannon perfect secrecy theorems across Sections
4 and 6–8 of Michael Stephen Fiske, *Dynamic Level Sets* (`arXiv:2602.22530v2`):

1. **Dynamical and Computational Separations (Sections 4 & 7)**:
   - Computable parametric family separation (`realization_ne_parametric_of_computable`,
     `realization_ne_parametric_eval_of_computable`).
   - Bifurcation / eventual-constant separation (`infinite_ne_of_not_computable`,
     `not_eventually_eq_const_of_not_computable`, `frequently_ne_succ_of_not_computable`,
     `realization_separations_of_finite`).
   - Non-autonomous `Dynamics.nonautonomousOrbit` orbit separation (`computable_nonautonomousOrbit`,
     `realization_ne_nonautonomousOrbit_of_computable`,
     `minskyEta3SelfModifiableSystem_omega_separates_nonautonomousOrbit`).
   - Variable-structure control menu `M : Fin m → (α → α)` separations for both open-loop switching
     (`variableStructureOrbit`, `computable_variableStructureOrbit`,
     `realization_ne_variableStructureOrbit_of_computable`) and state-feedback switching
     (`variableStructureFeedbackOrbit`, `computable_variableStructureFeedbackOrbit`,
     `realization_ne_variableStructureFeedbackOrbit_of_computable`).
2. **de Leeuw–Moore–Shannon–Shapiro (1956) PTM Escape (Sections 4, 7, 8 item 1)**:
   - Via `Computability.computable_of_probMachine_gt_half`, no computable-bias probabilistic
     Turing machine computes `D.realization`, `D.flattenedRealization`, or
     `minskyEta3DynamicLevelSet.realization` (contrasted with non-computable coin bias via
     `Computability.exists_probMachine_encoding_boolSeq`).
3. **Shannon Perfect Secrecy and Key-Space Cardinality Bounds (Sections 4, 6, 8 item 3)**:
   - Recalling `InformationTheory.HasPerfectSecrecy`, `cipherPMF`, `mutualInfo`, and
     `card_le_card_of_hasPerfectSecrecy` for secret instruction execution (`B s x`, specialized to
     `minskyAEMBooleanEquiv`) and masked `(instruction, b₃)` execution (`minskyAEMMaskedEncrypt`),
     together with finite-set preimage-cardinality invariance (`card_filter_apply_B_mem_eq`) and
     Shannon's key-space bound `card_le_card_minskyAEMBooleanEquiv`.

## Source correspondence

- `ms.tex`:
  Section 4 (, lines 343–367),
  Section 7 (`ms.tex`, lines 429–457),
  Section 8 (`ms.tex`, lines 458–490).
-/

public section

namespace Papers.arxiv_2602_22530

open scoped NNReal

/-! ### Parametric, Bifurcation, Non-Autonomous, and Variable-Structure Separations -/

section Separations

private lemma computable_ite_eq {α : Type*} [Primcodable α]
    (a : ℕ) (c : α) {f : ℕ → α} (hf : Computable f) :
    Computable (fun j ↦ if j = a then c else f j) := by
  obtain ⟨_, hd⟩ := Primrec.eq.comp Primrec.id (Primrec.const a)
  have hc : Computable (fun j : ℕ ↦ decide (j = a)) :=
    hd.to_comp.of_eq fun j ↦ by by_cases hj : j = a <;> simp [hj]
  refine (Computable.cond hc (Computable.const c) hf).of_eq fun j ↦ ?_
  by_cases hj : j = a <;> simp [hj]

private lemma computable_of_finite_ne {α : Type*} [Primcodable α] :
    ∀ (s : Finset ℕ) (r γ : ℕ → α), Computable γ →
      (∀ j : ℕ, j ∉ s → r j = γ j) → Computable r := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro r γ hγ hEq
    exact hγ.of_eq fun j ↦ (hEq j (Finset.notMem_empty j)).symm
  | insert a s ha ih =>
    intro r γ hγ hEq
    let r' : ℕ → α := fun j ↦ if j = a then γ a else r j
    have hr' : Computable r' := by
      refine ih r' γ hγ fun j hj ↦ ?_
      by_cases hja : j = a
      · simp [r', hja]
      · simp only [r', hja, ↓reduceIte]
        exact hEq j (by simp [Finset.mem_insert, hja, hj])
    refine (computable_ite_eq a (r a) hr').of_eq fun j ↦ ?_
    by_cases hja : j = a
    · simp [hja]
    · simp [r', hja]

/-- Any incomputable sequence `r : ℕ → α` disagrees with every computable sequence `γ : ℕ → α`
on an infinite set of steps `{j : ℕ | r j ≠ γ j}`. -/
theorem infinite_ne_of_not_computable {α : Type*} [Primcodable α]
    {r γ : ℕ → α} (hr : ¬ Computable r) (hγ : Computable γ) :
    {j : ℕ | r j ≠ γ j}.Infinite := by
  intro hfin
  have hrcomp : Computable r := by
    refine computable_of_finite_ne hfin.toFinset r γ hγ fun j hj ↦ ?_
    by_contra hne
    exact hj (hfin.mem_toFinset.mpr hne)
  exact hr hrcomp

/-- Any incomputable sequence differs from every constant `c : α` at infinitely many steps. -/
theorem infinite_ne_const_of_not_computable {α : Type*} [Primcodable α]
    {r : ℕ → α} (hr : ¬ Computable r) (c : α) :
    {j : ℕ | r j ≠ c}.Infinite :=
  infinite_ne_of_not_computable hr (Computable.const c)

/-- Computable parametric family separation (Section 4): over a finite state space `S`,
`D.realization` cannot coincide with any member `γ p` of a family of computable sequences
`γ : P → ℕ → (Fin n → Bool)`. -/
theorem realization_ne_parametric_of_computable
    {X S P : Type*} [Primcodable S] [Finite S] {n : ℕ}
    (D : DynamicLevelSetDecomposition X S n)
    (γ : P → ℕ → (Fin n → Bool)) (hγ : ∀ p : P, Computable (γ p)) (p : P) :
    D.realization ≠ γ p :=
  D.realization_ne_of_computable (γ p) (hγ p)

/-- Parametric evaluation separation (`ms.tex`, line 346): for any computable parameter map
`paramMap : Θ → (Fin n → Bool)` and computable parameter trajectory `θ : ℕ → Θ`, `D.realization`
cannot coincide with `j ↦ paramMap (θ j)` and differs from it at infinitely many steps. -/
theorem realization_ne_parametric_eval_of_computable
    {X S Θ : Type*} [Primcodable S] [Finite S] [Primcodable Θ] {n : ℕ}
    (D : DynamicLevelSetDecomposition X S n)
    (paramMap : Θ → (Fin n → Bool)) (hparam : Computable paramMap)
    {θ : ℕ → Θ} (hθ : Computable θ) :
    D.realization ≠ (fun j ↦ paramMap (θ j)) ∧
      {j : ℕ | D.realization j ≠ paramMap (θ j)}.Infinite :=
  have hcomp : Computable (fun j ↦ paramMap (θ j)) := hparam.comp hθ
  ⟨D.realization_ne_of_computable _ hcomp,
    infinite_ne_of_not_computable D.not_computable_realization hcomp⟩

/-- Bifurcation / equilibrium separation (Sections 4 & 7): an incomputable sequence can never
settle onto any constant value `c` from any step `N` onward. -/
theorem not_eventually_eq_const_of_not_computable {α : Type*} [Primcodable α]
    {r : ℕ → α} (hr : ¬ Computable r) :
    ¬ ∃ (N : ℕ) (c : α), ∀ j : ℕ, N ≤ j → r j = c := by
  rintro ⟨N, c, hstab⟩
  have hsub : {j : ℕ | r j ≠ c} ⊆ Set.Iio N := by
    intro j hj
    by_contra hge
    exact hj (hstab j (Nat.le_of_not_lt hge))
  exact (infinite_ne_const_of_not_computable hr c) ((Set.finite_Iio N).subset hsub)

/-- An incomputable sequence changes infinitely often (`∀ N, ∃ j ≥ N, r (j + 1) ≠ r j`). -/
theorem frequently_ne_succ_of_not_computable {α : Type*} [Primcodable α]
    {r : ℕ → α} (hr : ¬ Computable r) (N : ℕ) :
    ∃ j : ℕ, N ≤ j ∧ r (j + 1) ≠ r j := by
  by_contra hno
  push Not at hno
  apply not_eventually_eq_const_of_not_computable hr
  refine ⟨N, r N, fun j hj ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep := hno (N + k) (Nat.le_add_right N k)
    rw [← add_assoc]
    exact hstep.trans (ih (Nat.le_add_right N k))

/-- Specialization of the parametric/bifurcation separations to `D.realization` over finite `S`. -/
theorem realization_separations_of_finite
    {X S : Type*} [Primcodable S] [Finite S] {n : ℕ}
    (D : DynamicLevelSetDecomposition X S n) :
    (∀ (γ : ℕ → (Fin n → Bool)), Computable γ → {j : ℕ | D.realization j ≠ γ j}.Infinite) ∧
      (¬ ∃ (N : ℕ) (c : Fin n → Bool), ∀ j : ℕ, N ≤ j → D.realization j = c) ∧
      (∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ D.realization (j + 1) ≠ D.realization j) :=
  ⟨fun _ hγ ↦ infinite_ne_of_not_computable D.not_computable_realization hγ,
    not_eventually_eq_const_of_not_computable D.not_computable_realization,
    frequently_ne_succ_of_not_computable D.not_computable_realization⟩

/-- Every computable non-autonomous discrete system `(f : ℕ → α → α)` generates a computable
`Dynamics.nonautonomousOrbit f k₀ x₀` (`ms.tex`, Section 4 & Section 7). -/
theorem computable_nonautonomousOrbit {α : Type*} [Primcodable α]
    {f : ℕ → α → α} (hf : Computable (fun p : ℕ × α ↦ f p.1 p.2))
    (k₀ : ℕ) (x₀ : α) :
    Computable (Dynamics.nonautonomousOrbit f k₀ x₀) := by
  have hstep : Computable₂ (fun (_ : ℕ) (q : ℕ × α) ↦ f (k₀ + q.1) q.2) := by
    have hk : Computable (fun q : ℕ × (ℕ × α) ↦ (k₀ + q.2.1, q.2.2)) :=
      Computable.pair
        (Primrec.nat_add.to_comp.comp (Computable.const k₀) (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.snd)
    exact (hf.comp hk).to₂
  have hrec := Computable.nat_rec Computable.id (Computable.const x₀) hstep
  refine hrec.of_eq fun n ↦ ?_
  induction n with
  | zero => rw [Dynamics.nonautonomousOrbit_zero]; rfl
  | succ n ih => rw [Dynamics.nonautonomousOrbit_succ, ← ih]; rfl

/-- Separation from computable non-autonomous discrete dynamical systems: over finite `S`,
`D.realization` disagrees infinitely often with every `Dynamics.nonautonomousOrbit` generated by a
computable non-autonomous rule `f`. -/
theorem realization_ne_nonautonomousOrbit_of_computable
    {X S : Type*} [Primcodable S] [Finite S] {n : ℕ}
    (D : DynamicLevelSetDecomposition X S n)
    {f : ℕ → (Fin n → Bool) → (Fin n → Bool)}
    (hf : Computable (fun p : ℕ × (Fin n → Bool) ↦ f p.1 p.2))
    (k₀ : ℕ) (x₀ : Fin n → Bool) :
    D.realization ≠ Dynamics.nonautonomousOrbit f k₀ x₀ ∧
      {j : ℕ | D.realization j ≠ Dynamics.nonautonomousOrbit f k₀ x₀ j}.Infinite :=
  have horb := computable_nonautonomousOrbit hf k₀ x₀
  ⟨D.realization_ne_of_computable _ horb,
    infinite_ne_of_not_computable D.not_computable_realization horb⟩

/-- When driven by quantum randomness `ξ = minskyEta3DynamicLevelSet.ω`, the state trajectory of
`minskyEta3SelfModifiableSystem` disagrees infinitely often with every computable
`Dynamics.nonautonomousOrbit` (Sections 2, 6, 7 & 8 item 4). -/
theorem minskyEta3SelfModifiableSystem_omega_separates_nonautonomousOrbit
    (x₀ : Fin 15 → Bool) (s₀ : UTMInstructionDomain) (v₀ : Fin 15 → Bool)
    {f : ℕ → (Fin 15 → Bool) → (Fin 15 → Bool)}
    (hf : Computable (fun p : ℕ × (Fin 15 → Bool) ↦ f p.1 p.2))
    (k₀ : ℕ) (y₀ : Fin 15 → Bool) :
    (fun j ↦ (minskyEta3SelfModifiableSystem.trajectory minskyEta3DynamicLevelSet.ω x₀
        {(s₀, v₀)} j).1) ≠ Dynamics.nonautonomousOrbit f k₀ y₀ ∧
      {j : ℕ | (minskyEta3SelfModifiableSystem.trajectory minskyEta3DynamicLevelSet.ω x₀
        {(s₀, v₀)} j).1 ≠ Dynamics.nonautonomousOrbit f k₀ y₀ j}.Infinite := by
  have hnot := not_computable_minskyEta3SelfModifiableSystem_trajectory
    minskyEta3DynamicLevelSet.not_computable_ω x₀ s₀ v₀
  have horb := computable_nonautonomousOrbit hf k₀ y₀
  exact ⟨fun hEq ↦ hnot (hEq ▸ horb), infinite_ne_of_not_computable hnot horb⟩

/-- Trajectory of a variable-structure control system over a finite mode menu `M : Fin m → α → α`
governed by open-loop switching schedule `σ : ℕ → Fin m`. -/
def variableStructureOrbit {α : Type*} {m : ℕ}
    (M : Fin m → (α → α)) (σ : ℕ → Fin m) (x₀ : α) : ℕ → α :=
  Dynamics.nonautonomousOrbit (fun j x ↦ M (σ j) x) 0 x₀

/-- Trajectory of a variable-structure control system over a finite mode menu `M : Fin m → α → α`
governed by state-and-time feedback switching policy `σ : ℕ → α → Fin m`. -/
def variableStructureFeedbackOrbit {α : Type*} {m : ℕ}
    (M : Fin m → (α → α)) (σ : ℕ → α → Fin m) (x₀ : α) : ℕ → α :=
  Dynamics.nonautonomousOrbit (fun j x ↦ M (σ j x) x) 0 x₀

private lemma computable_menu_apply_succ {α : Type*} [Primcodable α] :
    ∀ {m : ℕ} (M : Fin (m + 1) → (α → α)), (∀ k : Fin (m + 1), Computable (M k)) →
      Computable (fun p : Fin (m + 1) × α ↦ M p.1 p.2)
  | 0, M, hM =>
    ((hM 0).comp Computable.snd).of_eq fun p ↦ by rw [Fin.eq_zero p.1]
  | m + 1, M, hM => by
    have htail : Computable (fun p : Fin (m + 1) × α ↦ M p.1.succ p.2) :=
      computable_menu_apply_succ (fun i ↦ M i.succ) (fun i ↦ hM i.succ)
    let predFin : Fin (m + 2) → Fin (m + 1) :=
      fun k ↦ if hk : k.1 = 0 then 0 else ⟨k.1 - 1, by omega⟩
    have hpred : Computable predFin := (Primrec.dom_finite predFin).to_comp
    have hzero : Computable (fun k : Fin (m + 2) ↦ decide (k = 0)) :=
      (Primrec.dom_finite _).to_comp
    refine (Computable.cond (hzero.comp Computable.fst)
      ((hM 0).comp Computable.snd)
      (htail.comp (Computable.pair (hpred.comp Computable.fst) Computable.snd))).of_eq ?_
    intro ⟨k, x⟩
    by_cases hk : k = 0
    · simp [hk]
    · have hkval : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
      have hsucc : (predFin k).succ = k := Fin.ext (by
        rw [Fin.val_succ]
        simp only [predFin, hkval, ↓reduceDIte]
        omega)
      simp [hk, hsucc]

/-- Any variable-structure control trajectory generated by a finite menu `M : Fin m → (α → α)` of
computable maps and a computable state-feedback switching law `σ : ℕ → α → Fin m` is
computable. -/
theorem computable_variableStructureFeedbackOrbit {α : Type*} [Primcodable α]
    {m : ℕ} (M : Fin m → (α → α)) (hM : ∀ k : Fin m, Computable (M k))
    {σ : ℕ → α → Fin m} (hσ : Computable (fun p : ℕ × α ↦ σ p.1 p.2)) (x₀ : α) :
    Computable (variableStructureFeedbackOrbit M σ x₀) := by
  cases m with
  | zero => exact (σ 0 x₀).elim0
  | succ m' =>
    have hmenu := computable_menu_apply_succ M hM
    have hf : Computable (fun p : ℕ × α ↦ M (σ p.1 p.2) p.2) :=
      hmenu.comp (Computable.pair hσ Computable.snd)
    exact computable_nonautonomousOrbit hf 0 x₀

/-- Any variable-structure control trajectory generated by a finite menu `M : Fin m → (α → α)` of
computable maps and a computable open-loop switching law `σ : ℕ → Fin m` is computable. -/
theorem computable_variableStructureOrbit {α : Type*} [Primcodable α]
    {m : ℕ} (M : Fin m → (α → α)) (hM : ∀ k : Fin m, Computable (M k))
    {σ : ℕ → Fin m} (hσ : Computable σ) (x₀ : α) :
    Computable (variableStructureOrbit M σ x₀) :=
  computable_variableStructureFeedbackOrbit M hM (hσ.comp Computable.fst) x₀

/-- Variable-structure open-loop control separation (Sections 4 & 7): `D.realization` cannot
coincide with any computable open-loop `variableStructureOrbit M σ x₀`, and differs from it at
infinitely many steps. -/
theorem realization_ne_variableStructureOrbit_of_computable
    {X S : Type*} [Primcodable S] [Finite S] {m n : ℕ}
    (D : DynamicLevelSetDecomposition X S n)
    (M : Fin m → ((Fin n → Bool) → (Fin n → Bool)))
    (hM : ∀ k : Fin m, Computable (M k))
    {σ : ℕ → Fin m} (hσ : Computable σ) (x₀ : Fin n → Bool) :
    D.realization ≠ variableStructureOrbit M σ x₀ ∧
      {j : ℕ | D.realization j ≠ variableStructureOrbit M σ x₀ j}.Infinite :=
  have horb := computable_variableStructureOrbit M hM hσ x₀
  ⟨D.realization_ne_of_computable _ horb,
    infinite_ne_of_not_computable D.not_computable_realization horb⟩

/-- Variable-structure state-feedback control separation (Sections 4 & 7): `D.realization` cannot
coincide with any computable feedback-switched `variableStructureFeedbackOrbit M σ x₀`, and differs
from it at infinitely many steps. -/
theorem realization_ne_variableStructureFeedbackOrbit_of_computable
    {X S : Type*} [Primcodable S] [Finite S] {m n : ℕ}
    (D : DynamicLevelSetDecomposition X S n)
    (M : Fin m → ((Fin n → Bool) → (Fin n → Bool)))
    (hM : ∀ k : Fin m, Computable (M k))
    {σ : ℕ → (Fin n → Bool) → Fin m}
    (hσ : Computable (fun p : ℕ × (Fin n → Bool) ↦ σ p.1 p.2))
    (x₀ : Fin n → Bool) :
    D.realization ≠ variableStructureFeedbackOrbit M σ x₀ ∧
      {j : ℕ | D.realization j ≠ variableStructureFeedbackOrbit M σ x₀ j}.Infinite :=
  have horb := computable_variableStructureFeedbackOrbit M hM hσ x₀
  ⟨D.realization_ne_of_computable _ horb,
    infinite_ne_of_not_computable D.not_computable_realization horb⟩

end Separations

/-! ### de Leeuw–Moore–Shannon–Shapiro (1956) Probabilistic Turing Machine Escape -/

section ProbabilisticTuringMachineEscape

/-- General de Leeuw–Moore–Shannon–Shapiro (1956) escape criterion: no probabilistic Turing
machine with a computable coin bias `p ∈ [0, 1]` can compute an incomputable sequence
`r : ℕ → α` (`ms.tex`, Section 4, Section 7, and Section 8 item 1). -/
theorem not_exists_probMachine_computing_of_not_computable
    {α : Type*} [Primcodable α] {r : ℕ → α} (hr : ¬ Computable r)
    {p : ℝ≥0} (hp : p ≤ 1) (hp_comp : Computability.cauchyRepReal.IsComputablePoint (p : ℝ)) :
    ¬ ∃ c : TauCeti.Oracle.Single.Code,
      ∀ j : ℕ, (1 / 2 : ℝ) <
        Computability.probMachineOutputProb p c j (Encodable.encode (r j)) := by
  rintro ⟨c, hc⟩
  have henc : Computable (fun j ↦ Encodable.encode (r j)) :=
    Computability.computable_of_probMachine_gt_half hp hp_comp c hc
  exact hr (Computable.encode_iff.mp henc)

private def decodeListWith {α : Type*} (default : α) (enc : α → ℕ) : List α → ℕ → α
  | [], _ => default
  | a :: as, m => if m = enc a then a else decodeListWith default enc as m

private lemma computable_decodeListWith {α : Type*} [Primcodable α]
    (default : α) (enc : α → ℕ) (L : List α) :
    Computable (decodeListWith default enc L) := by
  induction L with
  | nil => exact Computable.const default
  | cons a as ih => exact computable_ite_eq (enc a) a ih

private lemma decodeListWith_mem {α : Type*} (default : α) {enc : α → ℕ}
    (henc : Function.Injective enc) :
    ∀ {L : List α} {x : α}, x ∈ L → decodeListWith default enc L (enc x) = x
  | [], _, hx => by cases hx
  | a :: as, x, hx => by
    dsimp only [decodeListWith]
    by_cases h : enc x = enc a
    · simp only [h, ↓reduceIte]
      exact (henc h).symm
    · simp only [h, ↓reduceIte]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact absurd rfl h
      · exact decodeListWith_mem default henc hmem

/-- General finite-codomain de Leeuw–Moore–Shannon–Shapiro (1956) escape criterion: for any
injective encoding `enc : α → ℕ` of a finite type `α` and any computable coin bias `p ∈ [0, 1]`,
no probabilistic Turing machine computes an incomputable sequence `r : ℕ → α`. -/
theorem not_exists_probMachine_computing_of_finite_inj
    {α : Type*} [Primcodable α] [Finite α]
    {r : ℕ → α} (hr : ¬ Computable r)
    {enc : α → ℕ} (henc : Function.Injective enc)
    {p : ℝ≥0} (hp : p ≤ 1) (hp_comp : Computability.cauchyRepReal.IsComputablePoint (p : ℝ)) :
    ¬ ∃ c : TauCeti.Oracle.Single.Code,
      ∀ j : ℕ, (1 / 2 : ℝ) < Computability.probMachineOutputProb p c j (enc (r j)) := by
  classical
  let : Fintype α := Fintype.ofFinite α
  rintro ⟨c, hc⟩
  have hnat : Computable (fun j ↦ enc (r j)) :=
    Computability.computable_of_probMachine_gt_half hp hp_comp c hc
  let L : List α := (Finset.univ : Finset α).toList
  have hdec := (computable_decodeListWith (r 0) enc L).comp hnat
  have hcomp : Computable r := hdec.of_eq fun j ↦
    decodeListWith_mem (r 0) henc (Finset.mem_toList.mpr (Finset.mem_univ (r j)))
  exact hr hcomp

/-- Boolean `.toNat` specialization of `not_exists_probMachine_computing_of_not_computable`. -/
theorem not_exists_probMachine_computing_bool_of_not_computable
    {r : ℕ → Bool} (hr : ¬ Computable r)
    {p : ℝ≥0} (hp : p ≤ 1) (hp_comp : Computability.cauchyRepReal.IsComputablePoint (p : ℝ)) :
    ¬ ∃ c : TauCeti.Oracle.Single.Code,
      ∀ j : ℕ, (1 / 2 : ℝ) < Computability.probMachineOutputProb p c j (r j).toNat := by
  rintro ⟨c, hc⟩
  have hnat : Computable (fun j ↦ (r j).toNat) :=
    Computability.computable_of_probMachine_gt_half hp hp_comp c hc
  have hbool : Computable r := by
    obtain ⟨_, hd⟩ := Primrec.eq.comp Primrec.id (Primrec.const 0)
    have hzero : Computable (fun n : ℕ ↦ decide (n = 0)) :=
      hd.to_comp.of_eq fun n ↦ by by_cases hn : n = 0 <;> simp [hn]
    have hneq : Computable (fun n : ℕ ↦ bif decide (n = 0) then false else true) :=
      Computable.cond hzero (Computable.const false) (Computable.const true)
    refine (hneq.comp hnat).of_eq fun j ↦ ?_
    cases r j <;> rfl
  exact hr hbool

/-- No computable-bias probabilistic Turing machine can compute the step-`j` physical realization
sequence `D.realization` of a `DynamicLevelSetDecomposition` over finite `S` under any injective
encoding `enc : (Fin n → Bool) → ℕ`. -/
theorem not_exists_probMachine_computing_dynamicLevelSet_realization
    {X S : Type*} [Primcodable S] [Finite S] {n : ℕ}
    (D : DynamicLevelSetDecomposition X S n)
    {enc : (Fin n → Bool) → ℕ} (henc : Function.Injective enc)
    {p : ℝ≥0} (hp : p ≤ 1) (hp_comp : Computability.cauchyRepReal.IsComputablePoint (p : ℝ)) :
    ¬ ∃ c : TauCeti.Oracle.Single.Code,
      ∀ j : ℕ, (1 / 2 : ℝ) <
        Computability.probMachineOutputProb p c j (enc (D.realization j)) :=
  not_exists_probMachine_computing_of_finite_inj D.not_computable_realization henc hp hp_comp

/-- No computable-bias probabilistic Turing machine can compute the flattened observable firing
bitstream `D.flattenedRealization` (`n > 0`) over finite `S`. -/
theorem not_exists_probMachine_computing_dynamicLevelSet_flattenedRealization
    {X S : Type*} [Primcodable S] [Finite S] {n : ℕ} [NeZero n]
    (D : DynamicLevelSetDecomposition X S n)
    {p : ℝ≥0} (hp : p ≤ 1) (hp_comp : Computability.cauchyRepReal.IsComputablePoint (p : ℝ)) :
    ¬ ∃ c : TauCeti.Oracle.Single.Code,
      ∀ j : ℕ, (1 / 2 : ℝ) <
        Computability.probMachineOutputProb p c j (D.flattenedRealization j).toNat :=
  not_exists_probMachine_computing_bool_of_not_computable D.not_computable_flattenedRealization
    hp hp_comp

/-- Neither the 15-bit physical realization nor the flattened bitstream of
`minskyEta3DynamicLevelSet` can be computed by any computable-bias probabilistic Turing machine,
and in particular not by a fair-coin (`p = 1 / 2`) probabilistic Turing machine. -/
theorem not_exists_probMachine_computing_minskyEta3 :
    (∀ {p : ℝ≥0}, p ≤ 1 → Computability.cauchyRepReal.IsComputablePoint (p : ℝ) →
      ¬ ∃ c : TauCeti.Oracle.Single.Code, ∀ j : ℕ, (1 / 2 : ℝ) <
        Computability.probMachineOutputProb p c j
          (Encodable.encode (minskyEta3DynamicLevelSet.realization j))) ∧
    (¬ ∃ c : TauCeti.Oracle.Single.Code, ∀ j : ℕ, (1 / 2 : ℝ) <
      Computability.probMachineOutputProb (1 / 2 : ℝ≥0) c j
        (minskyEta3DynamicLevelSet.flattenedRealization j).toNat) := by
  refine ⟨fun hp hp_comp ↦
    not_exists_probMachine_computing_dynamicLevelSet_realization minskyEta3DynamicLevelSet
      Encodable.encode_injective hp hp_comp, ?_⟩
  have hhalf_le : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  have hhalf_comp : Computability.cauchyRepReal.IsComputablePoint ((1 / 2 : ℝ≥0) : ℝ) := by
    simpa using Computability.isComputablePoint_cauchyRepReal_rat (1 / 2)
  exact not_exists_probMachine_computing_dynamicLevelSet_flattenedRealization
    minskyEta3DynamicLevelSet hhalf_le hhalf_comp

/-- Sharp de Leeuw et al. (1956) contrast: if an arbitrary (possibly non-computable) coin bias
`p ∈ [0, 1]` is allowed, there exists a fixed probabilistic Turing machine `c` outputting
`minskyEta3DynamicLevelSet.flattenedRealization` with probability `≥ 2 / 3`. -/
theorem exists_probMachine_noncomputable_bias_minskyEta3 :
    ∃ (c : TauCeti.Oracle.Single.Code) (p : ℝ≥0), p ≤ 1 ∧
      ∀ j : ℕ, (2 / 3 : ℝ) ≤ Computability.probMachineOutputProb p c j
        (minskyEta3DynamicLevelSet.flattenedRealization j).toNat := by
  obtain ⟨c, hc⟩ := Computability.exists_probMachine_encoding_boolSeq
  obtain ⟨p, hp, hprob⟩ := hc minskyEta3DynamicLevelSet.flattenedRealization
  exact ⟨c, p, hp, hprob⟩

end ProbabilisticTuringMachineEscape

/-! ### Shannon Perfect Secrecy and Key-Space Bounds (Section 8 item 3) -/

section PerfectSecrecySection

/-- Preimage uniqueness: for every state `s ∈ S` and observable output `y ∈ {0, 1}^n`, there is
a unique random input `x ∈ {0, 1}^n` such that `B s x = y`. -/
theorem existsUnique_random_input_of_realization {S : Type*} {n : ℕ}
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool))) (s : S) (y : Fin n → Bool) :
    ∃! x : Fin n → Bool, B s x = y :=
  (B s).bijective.existsUnique y

/-- Finite cardinality invariance: for every instruction state `s ∈ S` and observable event
`A : Finset (Fin n → Bool)`, the number of inputs `x` with `B s x ∈ A` equals `A.card`. -/
theorem card_filter_apply_B_mem_eq {S : Type*} {n : ℕ}
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool))) (s : S)
    (A : Finset (Fin n → Bool)) :
    (Finset.univ.filter (fun x : Fin n → Bool ↦ B s x ∈ A)).card = A.card := by
  rw [← Finset.card_map (B s).toEmbedding]
  congr 1
  ext y
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
  refine ⟨?_, fun hy ↦ ⟨(B s).symm y, by simpa using hy, (B s).apply_symm_apply y⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact hx

/-- Shannon perfect secrecy for secret instruction execution (`ms.tex`, Section 8 item 3): for
any prior `pS : PMF S` on the instruction state and uniform random tuple `x ∈ {0, 1}^n`, the
physical firing realization `(x, s) ↦ B s x` achieves `InformationTheory.HasPerfectSecrecy` and
induces the uniform ciphertext distribution `PMF.uniformFintype (Fin n → Bool)`. -/
theorem hasPerfectSecrecy_blockTransform {S : Type*} {n : ℕ}
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool))) (pS : PMF S) :
    InformationTheory.HasPerfectSecrecy pS (PMF.uniformFintype (Fin n → Bool))
      (fun x s ↦ B s x) ∧
    InformationTheory.cipherPMF pS (PMF.uniformFintype (Fin n → Bool)) (fun x s ↦ B s x) =
      PMF.uniformFintype (Fin n → Bool) :=
  ⟨InformationTheory.hasPerfectSecrecy_of_uniformFintype_equiv pS B,
    InformationTheory.cipherPMF_uniformFintype_of_bijective pS _ (fun s _ ↦ (B s).bijective)⟩

/-- Vanishing Shannon mutual information `mutualInfo = 0` between instruction state `s ∈ S` and
observable firing pattern `B s x` under uniform random input `x ∈ {0, 1}^n`. -/
theorem mutualInfo_blockTransform_eq_zero {S : Type*}
    [MeasurableSpace S] [MeasurableSingletonClass S] {n : ℕ}
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool))) (pS : PMF S) :
    InformationTheory.mutualInfo
      (InformationTheory.cipherJointPMF pS (PMF.uniformFintype (Fin n → Bool))
        (fun x s ↦ B s x)).toMeasure = 0 :=
  InformationTheory.mutualInfo_cipherJointPMF_of_uniformFintype_bijective pS _
    (fun s _ ↦ (B s).bijective)

/-- Shannon perfect secrecy and zero mutual information for secret Minsky UTM instruction
execution under `minskyAEMBooleanEquiv`. -/
theorem perfectSecrecy_minskyAEMBooleanEquiv (pS : PMF UTMInstructionDomain) :
    InformationTheory.HasPerfectSecrecy pS (PMF.uniformFintype (Fin 15 → Bool))
      (fun x s ↦ minskyAEMBooleanEquiv s x) ∧
    InformationTheory.cipherPMF pS (PMF.uniformFintype (Fin 15 → Bool))
      (fun x s ↦ minskyAEMBooleanEquiv s x) = PMF.uniformFintype (Fin 15 → Bool) ∧
    InformationTheory.mutualInfo
      (InformationTheory.cipherJointPMF pS (PMF.uniformFintype (Fin 15 → Bool))
        (fun x s ↦ minskyAEMBooleanEquiv s x)).toMeasure = 0 :=
  ⟨(hasPerfectSecrecy_blockTransform minskyAEMBooleanEquiv pS).1,
    (hasPerfectSecrecy_blockTransform minskyAEMBooleanEquiv pS).2,
    mutualInfo_blockTransform_eq_zero minskyAEMBooleanEquiv pS⟩

/-- Shannon perfect secrecy and zero mutual information for masked `(instruction, b₃)` execution
under `minskyAEMMaskedEncrypt`: for any prior `pSB : PMF (UTMInstructionDomain × Bool)` and uniform
15-bit key `(x, r) ∈ {0, 1}¹⁴ × {0, 1}`, the physical firing vector leaks zero information about
either the active instruction `s` or the masked output bit `b₃`. -/
theorem perfectSecrecy_minskyAEMMaskedEncrypt (pSB : PMF (UTMInstructionDomain × Bool)) :
    InformationTheory.HasPerfectSecrecy pSB
      (PMF.uniformFintype ((Fin 14 → Bool) × Bool)) minskyAEMMaskedEncrypt ∧
    InformationTheory.cipherPMF pSB
      (PMF.uniformFintype ((Fin 14 → Bool) × Bool)) minskyAEMMaskedEncrypt =
      PMF.uniformFintype (Fin 15 → Bool) ∧
    InformationTheory.mutualInfo
      (InformationTheory.cipherJointPMF pSB
        (PMF.uniformFintype ((Fin 14 → Bool) × Bool)) minskyAEMMaskedEncrypt).toMeasure = 0 :=
  ⟨InformationTheory.hasPerfectSecrecy_of_uniformFintype_bijective pSB minskyAEMMaskedEncrypt
      (fun sb _ ↦ minskyAEMMaskedEncrypt_bijective sb),
    InformationTheory.cipherPMF_uniformFintype_of_bijective pSB minskyAEMMaskedEncrypt
      (fun sb _ ↦ minskyAEMMaskedEncrypt_bijective sb),
    InformationTheory.mutualInfo_cipherJointPMF_of_uniformFintype_bijective pSB
      minskyAEMMaskedEncrypt (fun sb _ ↦ minskyAEMMaskedEncrypt_bijective sb)⟩

private lemma minskyAEMBooleanEquiv_injective_in_state (x : Fin 15 → Bool) :
    Function.Injective (fun s : UTMInstructionDomain ↦ minskyAEMBooleanEquiv s x) := by
  intro s₁ s₂ hEq
  have hmask : ∀ i : Fin 14, minskyInstrMask s₁ i = minskyInstrMask s₂ i := fun i ↦ by
    have hi := congrArg (fun v : Fin 15 → Bool ↦ v i.castSucc) hEq
    dsimp only at hi
    rw [minskyAEMBooleanEquiv_apply_castSucc, minskyAEMBooleanEquiv_apply_castSucc] at hi
    cases h0 : x i.castSucc <;> cases h1 : minskyInstrMask s₁ i <;>
      cases h2 : minskyInstrMask s₂ i <;> simp_all
  ext j
  · fin_cases j
    · simpa using hmask 0
    · simpa using hmask 1
    · simpa using hmask 2
  · fin_cases j
    · simpa using hmask 3
    · simpa using hmask 4

/-- Shannon key-space and ciphertext-space cardinality lower bounds for `minskyAEMBooleanEquiv`:
for every full-support instruction distribution `pS` and any random-input distribution `pK`
achieving `InformationTheory.HasPerfectSecrecy`, both the observable ciphertext support and the key
distribution support have cardinality at least `Fintype.card UTMInstructionDomain` (`32`), and
`Fintype.card UTMInstructionDomain ≤ Fintype.card (Fin 15 → Bool)`. -/
theorem card_le_card_minskyAEMBooleanEquiv (pS : PMF UTMInstructionDomain)
    (hsupp : ∀ s, pS s ≠ 0) (pK : PMF (Fin 15 → Bool))
    (hsec : InformationTheory.HasPerfectSecrecy pS pK
      (fun x s ↦ minskyAEMBooleanEquiv s x)) :
    Fintype.card UTMInstructionDomain ≤
        (InformationTheory.cipherPMF pS pK (fun x s ↦ minskyAEMBooleanEquiv s x)).support.ncard ∧
      Fintype.card UTMInstructionDomain ≤ pK.support.ncard ∧
      Fintype.card UTMInstructionDomain ≤ Fintype.card (Fin 15 → Bool) := by
  have hsupp_eq : pS.support = Set.univ := by
    ext s
    simp [PMF.mem_support_iff, hsupp s]
  have hdec : ∀ x : Fin 15 → Bool,
      Function.Injective (fun s ↦ minskyAEMBooleanEquiv s x) :=
    minskyAEMBooleanEquiv_injective_in_state
  have h1 := InformationTheory.card_support_le_of_hasPerfectSecrecy pS pK
    (fun x s ↦ minskyAEMBooleanEquiv s x) hsec fun x _ ↦ (hdec x).injOn
  have h2 := InformationTheory.card_le_card_of_hasPerfectSecrecy pS pK
    (fun x s ↦ minskyAEMBooleanEquiv s x) hsupp hsec hdec
  rw [hsupp_eq, Set.ncard_univ, Nat.card_eq_fintype_card] at h1
  exact ⟨h1.1, h1.2, h2.1⟩

end PerfectSecrecySection

end Papers.arxiv_2602_22530
