module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Othman Q. Malhas, Bacim Alali, "Quantum
   uncertainty in a macroscopic domain", arXiv:2608.09262 (v1),
   https://arxiv.org/abs/2608.09262v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09262.Prerequisites.Logic.NonClassical.PartialBooleanAlgebra
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2608_09262.CoreTheory
public import Papers.arxiv_2608_09262.FiniteDimKS
public import Papers.arxiv_2608_09262.ObservablesDynamics
public import Papers.arxiv_2608_09262.V12
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Applications of `V₁₂`: Observables, Uncertainty, Measurement Back-Action, and Hidden Variables

This module formalizes §§11.1, 11.3, 12, 13, 14, 15, and Appendix C of
*Quantum uncertainty in a macroscopic domain* (`arXiv:2608.09262v1`) by Othman Q. Malhas and
Bacim Alali on `V12`, using only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Observables `P₀, Q₀`, lexicon, and macroscopic world (§§11.1, 11.3, 12)**: real-valued
   `Observable V12` constructions `obsP0` and `obsQ0`, PVM value tables, non-compatibility
   (`¬ AreCompatibleObs P₀ Q₀`), the `IsSynonymous` lexicon (`v12_lexicon`), and sample
   macroscopic axioms `(A1)`–`(A8)`.
2. **Intrinsic lift, outcomes, pointer sets, and model counts (§13, App. C)**: `v12Intrinsic`,
   bridge theorems connecting `Outloc`, `modelPointerSet`, `IsSharp`, `IsActualizable`,
   `uncertainty`, and `IsDispersionFree` to computable checks, the empty-pointer and sharp
   non-dispersion-free witnesses (`v12_empty_pointer_and_sharp_non_dispfree`), exact finite
   model counts (`53`, `5`, `18`, `11`), and the simple uncertainty example (`M₅`).
3. **Measurement back-action and hidden variables (§§14–15)**: `v12_backaction` via `measUpdate`
   and `Outglob` (including the transition `M₅ ↦ {9}*`), the five `TwoValuedHom V12` extensions
   (`fiveV12Homs`), the dispersion-free witness `M₇ = {7}*`, and the partial Boolean algebra
   embedding `v12BoolEmbed : V12 → Set (Fin 5)`.
-/

public section

namespace Papers.arxiv_2608_09262

open PropositionalLogic PartialBooleanAlgebra

open scoped _root_.Papers.arxiv_2608_09262

/-! ### 1. Observables `P₀, Q₀`, Lexicon, and Macroscopic Axioms (§§11.1, 11.3, 12) -/

private def p0Atoms : Fin 3 → V12 | 0 => .v5 | 1 => .v7 | 2 => .v3
private def q0Atoms : Fin 3 → V12 | 0 => .v11 | 1 => .v7 | 2 => .v9
private def eig3 (l₁ l₂ l₃ : ℝ) : Fin 3 → ℝ | 0 => l₁ | 1 => l₂ | 2 => l₃

private theorem p0Atoms_inj : Function.Injective p0Atoms := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [p0Atoms]
private theorem q0Atoms_inj : Function.Injective q0Atoms := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [q0Atoms]
private theorem range_p0Atoms : Set.range p0Atoms = v12E1 := by
  ext x; refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp [p0Atoms, v12E1_def]
  · rw [v12E1_def] at hx; rcases hx with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
private theorem range_q0Atoms : Set.range q0Atoms = v12E2 := by
  ext x; refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp [q0Atoms, v12E2_def]
  · rw [v12E2_def] at hx; rcases hx with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
private theorem eig3_inj {l₁ l₂ l₃ : ℝ} (h12 : l₁ ≠ l₂) (h13 : l₁ ≠ l₃) (h23 : l₂ ≠ l₃) :
    Function.Injective (eig3 l₁ l₂ l₃) := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [eig3, h12.symm, h13.symm, h23.symm]

/-- Observable `P₀ : Observable V12` (`eq:obs1`) on frame `{5, 7, 3}` with eigenvalues
`r₁, r₂, r₃`. -/
noncomputable def obsP0 (r₁ r₂ r₃ : ℝ) (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃) (hr23 : r₂ ≠ r₃) :
    Observable V12 :=
  Observable.ofFin p0Atoms (range_p0Atoms.symm ▸ (v12_isFrame_iff v12E1).mpr (Or.inl rfl))
    (eig3 r₁ r₂ r₃) (eig3_inj hr12 hr13 hr23)

/-- Observable `Q₀ : Observable V12` (`eq:obs2`) on frame `{11, 7, 9}` with eigenvalues
`t₁, t₂, t₃`. -/
noncomputable def obsQ0 (t₁ t₂ t₃ : ℝ) (ht12 : t₁ ≠ t₂) (ht13 : t₁ ≠ t₃) (ht23 : t₂ ≠ t₃) :
    Observable V12 :=
  Observable.ofFin q0Atoms (range_q0Atoms.symm ▸ (v12_isFrame_iff v12E2).mpr (Or.inr rfl))
    (eig3 t₁ t₂ t₃) (eig3_inj ht12 ht13 ht23)

/-- The frame of `obsP0` as a set is `v12E1 = {5, 7, 3}`. -/
theorem obsP0_frame (r₁ r₂ r₃ : ℝ) (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃) (hr23 : r₂ ≠ r₃) :
    ((obsP0 r₁ r₂ r₃ hr12 hr13 hr23).frame : Set V12) = v12E1 :=
  (Observable.ofFin_frame _ _ _ _).trans range_p0Atoms

/-- The frame of `obsQ0` as a set is `v12E2 = {11, 7, 9}`. -/
theorem obsQ0_frame (t₁ t₂ t₃ : ℝ) (ht12 : t₁ ≠ t₂) (ht13 : t₁ ≠ t₃) (ht23 : t₂ ≠ t₃) :
    ((obsQ0 t₁ t₂ t₃ ht12 ht13 ht23).frame : Set V12) = v12E2 :=
  (Observable.ofFin_frame _ _ _ _).trans range_q0Atoms

/-- The spectrum of `obsP0` is `{r₁, r₂, r₃}`. -/
theorem obsP0_spec (r₁ r₂ r₃ : ℝ) (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃) (hr23 : r₂ ≠ r₃) :
    (obsP0 r₁ r₂ r₃ hr12 hr13 hr23).spec = {r₁, r₂, r₃} := by
  dsimp only [obsP0]
  rw [Observable.ofFin_spec p0Atoms p0Atoms_inj]
  ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i <;> simp_all [eig3]
  · rcases h with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- The spectrum of `obsQ0` is `{t₁, t₂, t₃}`. -/
theorem obsQ0_spec (t₁ t₂ t₃ : ℝ) (ht12 : t₁ ≠ t₂) (ht13 : t₁ ≠ t₃) (ht23 : t₂ ≠ t₃) :
    (obsQ0 t₁ t₂ t₃ ht12 ht13 ht23).spec = {t₁, t₂, t₃} := by
  dsimp only [obsQ0]
  rw [Observable.ofFin_spec q0Atoms q0Atoms_inj]
  ext t; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i <;> simp_all [eig3]
  · rcases h with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- The range component of `obsP0` is `v12B1`. -/
theorem obsP0_rangeComponent (r₁ r₂ r₃ : ℝ) (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃)
    (hr23 : r₂ ≠ r₃) :
    (obsP0 r₁ r₂ r₃ hr12 hr13 hr23).rangeComponent = v12B1 :=
  (Observable.rangeComponent_eq_of_subset v12_isAtomicPBA _ v12B1_mem_components (by
    rw [obsP0_frame, v12E1_def]
    rintro x (rfl | rfl | rfl) <;> (rw [mem_v12B1_iff]; decide))).symm

/-- The range component of `obsQ0` is `v12B2`. -/
theorem obsQ0_rangeComponent (t₁ t₂ t₃ : ℝ) (ht12 : t₁ ≠ t₂) (ht13 : t₁ ≠ t₃)
    (ht23 : t₂ ≠ t₃) :
    (obsQ0 t₁ t₂ t₃ ht12 ht13 ht23).rangeComponent = v12B2 :=
  (Observable.rangeComponent_eq_of_subset v12_isAtomicPBA _ v12B2_mem_components (by
    rw [obsQ0_frame, v12E2_def]
    rintro x (rfl | rfl | rfl) <;> (rw [mem_v12B2_iff]; decide))).symm

/-- Every value of `obsP0` lies in `v12B1`. -/
theorem obsP0_apply_mem_v12B1 (r₁ r₂ r₃ : ℝ) (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃)
    (hr23 : r₂ ≠ r₃) (E : Set ℝ) :
    (obsP0 r₁ r₂ r₃ hr12 hr13 hr23).apply E ∈ v12B1 :=
  obsP0_rangeComponent r₁ r₂ r₃ hr12 hr13 hr23 ▸
    (obsP0 r₁ r₂ r₃ hr12 hr13 hr23).apply_mem_rangeComponent E

/-- Every value of `obsQ0` lies in `v12B2`. -/
theorem obsQ0_apply_mem_v12B2 (t₁ t₂ t₃ : ℝ) (ht12 : t₁ ≠ t₂) (ht13 : t₁ ≠ t₃)
    (ht23 : t₂ ≠ t₃) (E : Set ℝ) :
    (obsQ0 t₁ t₂ t₃ ht12 ht13 ht23).apply E ∈ v12B2 :=
  obsQ0_rangeComponent t₁ t₂ t₃ ht12 ht13 ht23 ▸
    (obsQ0 t₁ t₂ t₃ ht12 ht13 ht23).apply_mem_rangeComponent E

/-- `(obsP0 ...).apply E` depends only on `E ∩ {r₁, r₂, r₃}`. -/
theorem obsP0_inter_spec (r₁ r₂ r₃ : ℝ) (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃) (hr23 : r₂ ≠ r₃)
    (E : Set ℝ) :
    (obsP0 r₁ r₂ r₃ hr12 hr13 hr23).apply (E ∩ {r₁, r₂, r₃}) =
      (obsP0 r₁ r₂ r₃ hr12 hr13 hr23).apply E :=
  (obsP0 r₁ r₂ r₃ hr12 hr13 hr23).apply_eq_of_inter_spec_eq (by
    rw [obsP0_spec]; simp)

/-- `(obsQ0 ...).apply E` depends only on `E ∩ {t₁, t₂, t₃}`. -/
theorem obsQ0_inter_spec (t₁ t₂ t₃ : ℝ) (ht12 : t₁ ≠ t₂) (ht13 : t₁ ≠ t₃) (ht23 : t₂ ≠ t₃)
    (E : Set ℝ) :
    (obsQ0 t₁ t₂ t₃ ht12 ht13 ht23).apply (E ∩ {t₁, t₂, t₃}) =
      (obsQ0 t₁ t₂ t₃ ht12 ht13 ht23).apply E :=
  (obsQ0 t₁ t₂ t₃ ht12 ht13 ht23).apply_eq_of_inter_spec_eq (by
    rw [obsQ0_spec]; simp)

private theorem obsP0_eig_v5 (r₁ r₂ r₃ : ℝ) (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃) (hr23 : r₂ ≠ r₃)
    (h5 : .v5 ∈ (obsP0 r₁ r₂ r₃ hr12 hr13 hr23).frame) :
    (obsP0 r₁ r₂ r₃ hr12 hr13 hr23).eig ⟨.v5, h5⟩ = r₁ :=
  Observable.ofFin_eig p0Atoms p0Atoms_inj _ (eig3 r₁ r₂ r₃) _ 0 h5

private theorem obsP0_eig_v7 (r₁ r₂ r₃ : ℝ) (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃) (hr23 : r₂ ≠ r₃)
    (h7 : .v7 ∈ (obsP0 r₁ r₂ r₃ hr12 hr13 hr23).frame) :
    (obsP0 r₁ r₂ r₃ hr12 hr13 hr23).eig ⟨.v7, h7⟩ = r₂ :=
  Observable.ofFin_eig p0Atoms p0Atoms_inj _ (eig3 r₁ r₂ r₃) _ 1 h7

private theorem obsP0_eig_v3 (r₁ r₂ r₃ : ℝ) (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃) (hr23 : r₂ ≠ r₃)
    (h3 : .v3 ∈ (obsP0 r₁ r₂ r₃ hr12 hr13 hr23).frame) :
    (obsP0 r₁ r₂ r₃ hr12 hr13 hr23).eig ⟨.v3, h3⟩ = r₃ :=
  Observable.ofFin_eig p0Atoms p0Atoms_inj _ (eig3 r₁ r₂ r₃) _ 2 h3

private theorem obsQ0_eig_v11 (t₁ t₂ t₃ : ℝ) (ht12 : t₁ ≠ t₂) (ht13 : t₁ ≠ t₃) (ht23 : t₂ ≠ t₃)
    (h11 : .v11 ∈ (obsQ0 t₁ t₂ t₃ ht12 ht13 ht23).frame) :
    (obsQ0 t₁ t₂ t₃ ht12 ht13 ht23).eig ⟨.v11, h11⟩ = t₁ :=
  Observable.ofFin_eig q0Atoms q0Atoms_inj _ (eig3 t₁ t₂ t₃) _ 0 h11

private theorem obsQ0_eig_v7 (t₁ t₂ t₃ : ℝ) (ht12 : t₁ ≠ t₂) (ht13 : t₁ ≠ t₃) (ht23 : t₂ ≠ t₃)
    (h7 : .v7 ∈ (obsQ0 t₁ t₂ t₃ ht12 ht13 ht23).frame) :
    (obsQ0 t₁ t₂ t₃ ht12 ht13 ht23).eig ⟨.v7, h7⟩ = t₂ :=
  Observable.ofFin_eig q0Atoms q0Atoms_inj _ (eig3 t₁ t₂ t₃) _ 1 h7

private theorem obsQ0_eig_v9 (t₁ t₂ t₃ : ℝ) (ht12 : t₁ ≠ t₂) (ht13 : t₁ ≠ t₃) (ht23 : t₂ ≠ t₃)
    (h9 : .v9 ∈ (obsQ0 t₁ t₂ t₃ ht12 ht13 ht23).frame) :
    (obsQ0 t₁ t₂ t₃ ht12 ht13 ht23).eig ⟨.v9, h9⟩ = t₃ :=
  Observable.ofFin_eig q0Atoms q0Atoms_inj _ (eig3 t₁ t₂ t₃) _ 2 h9

private theorem obs_apply_union_v12 (P : Observable V12) (E F : Set ℝ) :
    P.apply (E ∪ F) = P.apply E ⊔ P.apply F := by
  rw [← P.apply_union E F, v12_compatible_sup_eq]

/-- Explicit value table for `(obsP0 ...).apply` on all `8` subsets of `{r₁, r₂, r₃}`
(`eq:obs1`). -/
theorem obsP0_table {r₁ r₂ r₃ : ℝ} (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃) (hr23 : r₂ ≠ r₃) :
    let P₀ := obsP0 r₁ r₂ r₃ hr12 hr13 hr23
    P₀.apply ∅ = .v0 ∧ P₀.apply {r₁} = .v5 ∧ P₀.apply {r₂} = .v7 ∧ P₀.apply {r₃} = .v3 ∧
    P₀.apply {r₁, r₂} = .v2 ∧ P₀.apply {r₁, r₃} = .v6 ∧ P₀.apply {r₂, r₃} = .v4 ∧
    P₀.apply {r₁, r₂, r₃} = .v1 := by
  intro P₀
  have h5 : V12.v5 ∈ P₀.frame := Finset.mem_coe.mp (by rw [obsP0_frame]; simp [v12E1_def])
  have h7 : V12.v7 ∈ P₀.frame := Finset.mem_coe.mp (by rw [obsP0_frame]; simp [v12E1_def])
  have h3 : V12.v3 ∈ P₀.frame := Finset.mem_coe.mp (by rw [obsP0_frame]; simp [v12E1_def])
  have hr1 : P₀.apply {r₁} = .v5 := by
    rw [← obsP0_eig_v5 r₁ r₂ r₃ hr12 hr13 hr23 h5, P₀.apply_singleton_eig ⟨.v5, h5⟩]
  have hr2 : P₀.apply {r₂} = .v7 := by
    rw [← obsP0_eig_v7 r₁ r₂ r₃ hr12 hr13 hr23 h7, P₀.apply_singleton_eig ⟨.v7, h7⟩]
  have hr3 : P₀.apply {r₃} = .v3 := by
    rw [← obsP0_eig_v3 r₁ r₂ r₃ hr12 hr13 hr23 h3, P₀.apply_singleton_eig ⟨.v3, h3⟩]
  have h12 : P₀.apply {r₁, r₂} = .v2 := by
    rw [Set.insert_eq r₁ {r₂}, obs_apply_union_v12, hr1, hr2]; decide
  have h13 : P₀.apply {r₁, r₃} = .v6 := by
    rw [Set.insert_eq r₁ {r₃}, obs_apply_union_v12, hr1, hr3]; decide
  have h23 : P₀.apply {r₂, r₃} = .v4 := by
    rw [Set.insert_eq r₂ {r₃}, obs_apply_union_v12, hr2, hr3]; decide
  have h123 : P₀.apply {r₁, r₂, r₃} = .v1 := by
    rw [← Set.singleton_union, obs_apply_union_v12, hr1, h23]; decide
  exact ⟨P₀.apply_empty.trans v12_bot_eq, hr1, hr2, hr3, h12, h13, h23, h123⟩

/-- Explicit value table for `(obsQ0 ...).apply` on all `8` subsets of `{t₁, t₂, t₃}`
(`eq:obs2`). -/
theorem obsQ0_table {t₁ t₂ t₃ : ℝ} (ht12 : t₁ ≠ t₂) (ht13 : t₁ ≠ t₃) (ht23 : t₂ ≠ t₃) :
    let Q₀ := obsQ0 t₁ t₂ t₃ ht12 ht13 ht23
    Q₀.apply ∅ = .v0 ∧ Q₀.apply {t₁} = .v11 ∧ Q₀.apply {t₂} = .v7 ∧ Q₀.apply {t₃} = .v9 ∧
    Q₀.apply {t₁, t₂} = .v8 ∧ Q₀.apply {t₁, t₃} = .v6 ∧ Q₀.apply {t₂, t₃} = .v10 ∧
    Q₀.apply {t₁, t₂, t₃} = .v1 := by
  intro Q₀
  have h11 : V12.v11 ∈ Q₀.frame := Finset.mem_coe.mp (by rw [obsQ0_frame]; simp [v12E2_def])
  have h7 : V12.v7 ∈ Q₀.frame := Finset.mem_coe.mp (by rw [obsQ0_frame]; simp [v12E2_def])
  have h9 : V12.v9 ∈ Q₀.frame := Finset.mem_coe.mp (by rw [obsQ0_frame]; simp [v12E2_def])
  have ht1 : Q₀.apply {t₁} = .v11 := by
    rw [← obsQ0_eig_v11 t₁ t₂ t₃ ht12 ht13 ht23 h11, Q₀.apply_singleton_eig ⟨.v11, h11⟩]
  have ht2 : Q₀.apply {t₂} = .v7 := by
    rw [← obsQ0_eig_v7 t₁ t₂ t₃ ht12 ht13 ht23 h7, Q₀.apply_singleton_eig ⟨.v7, h7⟩]
  have ht3 : Q₀.apply {t₃} = .v9 := by
    rw [← obsQ0_eig_v9 t₁ t₂ t₃ ht12 ht13 ht23 h9, Q₀.apply_singleton_eig ⟨.v9, h9⟩]
  have h12 : Q₀.apply {t₁, t₂} = .v8 := by
    rw [Set.insert_eq t₁ {t₂}, obs_apply_union_v12, ht1, ht2]; decide
  have h13 : Q₀.apply {t₁, t₃} = .v6 := by
    rw [Set.insert_eq t₁ {t₃}, obs_apply_union_v12, ht1, ht3]; decide
  have h23 : Q₀.apply {t₂, t₃} = .v10 := by
    rw [Set.insert_eq t₂ {t₃}, obs_apply_union_v12, ht2, ht3]; decide
  have h123 : Q₀.apply {t₁, t₂, t₃} = .v1 := by
    rw [← Set.singleton_union, obs_apply_union_v12, ht1, h23]; decide
  exact ⟨Q₀.apply_empty.trans v12_bot_eq, ht1, ht2, ht3, h12, h13, h23, h123⟩

private theorem obs3_apply_eq_aux (P : Observable V12) (E : Set ℝ) {a₁ a₂ a₃ : V12}
    {l₁ l₂ l₃ : ℝ} (hspec : P.apply (E ∩ {l₁, l₂, l₃}) = P.apply E)
    (ht0 : P.apply ∅ = .v0) (ht1 : P.apply {l₁} = a₁) (ht2 : P.apply {l₂} = a₂)
    (ht3 : P.apply {l₃} = a₃) (ht12 : P.apply {l₁, l₂} = a₁ ⊔ a₂)
    (ht13 : P.apply {l₁, l₃} = a₁ ⊔ a₃) (ht23 : P.apply {l₂, l₃} = a₂ ⊔ a₃)
    (ht123 : P.apply {l₁, l₂, l₃} = a₁ ⊔ a₂ ⊔ a₃) :
    let _ : DecidablePred (· ∈ E) := Classical.decPred _
    P.apply E =
      (if l₁ ∈ E then a₁ else .v0) ⊔ (if l₂ ∈ E then a₂ else .v0) ⊔
        (if l₃ ∈ E then a₃ else .v0) := by
  classical
  rw [← hspec]
  by_cases h1 : l₁ ∈ E <;> by_cases h2 : l₂ ∈ E <;> by_cases h3 : l₃ ∈ E
  · have hs : E ∩ {l₁, l₂, l₃} = {l₁, l₂, l₃} :=
      Set.inter_eq_right.mpr (by rintro x (rfl | rfl | rfl) <;> assumption)
    rw [hs, ht123]; simp [h1, h2, h3]
  · have hs : E ∩ {l₁, l₂, l₃} = {l₁, l₂} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hxE, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
      · rcases hx with rfl | rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl, False.elim (h3 hxE)]
      · rcases hx with rfl | rfl
        exacts [⟨h1, Or.inl rfl⟩, ⟨h2, Or.inr (Or.inl rfl)⟩]
    rw [hs, ht12]; simp [h1, h2, h3, ← v12_bot_eq]
  · have hs : E ∩ {l₁, l₂, l₃} = {l₁, l₃} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hxE, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
      · rcases hx with rfl | rfl | rfl
        exacts [Or.inl rfl, False.elim (h2 hxE), Or.inr rfl]
      · rcases hx with rfl | rfl
        exacts [⟨h1, Or.inl rfl⟩, ⟨h3, Or.inr (Or.inr rfl)⟩]
    rw [hs, ht13]; simp [h1, h2, h3, ← v12_bot_eq]
  · have hs : E ∩ {l₁, l₂, l₃} = {l₁} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hxE, hx⟩ ↦ ?_, fun hx ↦ ⟨hx ▸ h1, Or.inl hx⟩⟩
      rcases hx with rfl | rfl | rfl
      exacts [rfl, False.elim (h2 hxE), False.elim (h3 hxE)]
    rw [hs, ht1]; simp [h1, h2, h3, ← v12_bot_eq]
  · have hs : E ∩ {l₁, l₂, l₃} = {l₂, l₃} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hxE, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
      · rcases hx with rfl | rfl | rfl
        exacts [False.elim (h1 hxE), Or.inl rfl, Or.inr rfl]
      · rcases hx with rfl | rfl
        exacts [⟨h2, Or.inr (Or.inl rfl)⟩, ⟨h3, Or.inr (Or.inr rfl)⟩]
    rw [hs, ht23]; simp [h1, h2, h3, ← v12_bot_eq]
  · have hs : E ∩ {l₁, l₂, l₃} = {l₂} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hxE, hx⟩ ↦ ?_, fun hx ↦ ⟨hx ▸ h2, Or.inr (Or.inl hx)⟩⟩
      rcases hx with rfl | rfl | rfl
      exacts [False.elim (h1 hxE), rfl, False.elim (h3 hxE)]
    rw [hs, ht2]; simp [h1, h2, h3, ← v12_bot_eq]
  · have hs : E ∩ {l₁, l₂, l₃} = {l₃} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hxE, hx⟩ ↦ ?_, fun hx ↦ ⟨hx ▸ h3, Or.inr (Or.inr hx)⟩⟩
      rcases hx with rfl | rfl | rfl
      exacts [False.elim (h1 hxE), False.elim (h2 hxE), rfl]
    rw [hs, ht3]; simp [h1, h2, h3, ← v12_bot_eq]
  · have hs : E ∩ {l₁, l₂, l₃} = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨hxE, rfl | rfl | rfl⟩ <;> contradiction
    rw [hs, ht0]; simp [h1, h2, h3, ← v12_bot_eq]

/-- Closed-form join evaluation of `(obsP0 ...).apply E` (`eq:obs1`). -/
theorem obsP0_apply_eq {r₁ r₂ r₃ : ℝ} (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃) (hr23 : r₂ ≠ r₃)
    (E : Set ℝ) :
    let _ : DecidablePred (· ∈ E) := Classical.decPred _
    (obsP0 r₁ r₂ r₃ hr12 hr13 hr23).apply E =
      (if r₁ ∈ E then .v5 else .v0) ⊔ (if r₂ ∈ E then .v7 else .v0) ⊔
        (if r₃ ∈ E then .v3 else .v0) := by
  classical
  have ht := obsP0_table hr12 hr13 hr23
  simpa using obs3_apply_eq_aux (obsP0 r₁ r₂ r₃ hr12 hr13 hr23) E
    (obsP0_inter_spec r₁ r₂ r₃ hr12 hr13 hr23 E) ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1
    (ht.2.2.2.2.1.trans (by decide)) (ht.2.2.2.2.2.1.trans (by decide))
    (ht.2.2.2.2.2.2.1.trans (by decide)) (ht.2.2.2.2.2.2.2.trans (by decide))

/-- Closed-form join evaluation of `(obsQ0 ...).apply E` (`eq:obs2`). -/
theorem obsQ0_apply_eq {t₁ t₂ t₃ : ℝ} (ht12 : t₁ ≠ t₂) (ht13 : t₁ ≠ t₃) (ht23 : t₂ ≠ t₃)
    (E : Set ℝ) :
    let _ : DecidablePred (· ∈ E) := Classical.decPred _
    (obsQ0 t₁ t₂ t₃ ht12 ht13 ht23).apply E =
      (if t₁ ∈ E then .v11 else .v0) ⊔ (if t₂ ∈ E then .v7 else .v0) ⊔
        (if t₃ ∈ E then .v9 else .v0) := by
  classical
  have ht := obsQ0_table ht12 ht13 ht23
  simpa using obs3_apply_eq_aux (obsQ0 t₁ t₂ t₃ ht12 ht13 ht23) E
    (obsQ0_inter_spec t₁ t₂ t₃ ht12 ht13 ht23 E) ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1
    (ht.2.2.2.2.1.trans (by decide)) (ht.2.2.2.2.2.1.trans (by decide))
    (ht.2.2.2.2.2.2.1.trans (by decide)) (ht.2.2.2.2.2.2.2.trans (by decide))

/-- Incompatibility of `obsP0` and `obsQ0` (`subsec:obsv12`): `P₀({r₁, r₂}) = 2` and
`Q₀({t₃}) = 9` are incompatible, so `¬ AreCompatibleObs P₀ Q₀`. -/
theorem obsP0_not_compatible_obsQ0 {r₁ r₂ r₃ t₁ t₂ t₃ : ℝ}
    (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃) (hr23 : r₂ ≠ r₃)
    (ht12 : t₁ ≠ t₂) (ht13 : t₁ ≠ t₃) (ht23 : t₂ ≠ t₃) :
    let P₀ := obsP0 r₁ r₂ r₃ hr12 hr13 hr23
    let Q₀ := obsQ0 t₁ t₂ t₃ ht12 ht13 ht23
    ¬ AreCompatibleObs P₀ Q₀ ∧ ¬ Compatible (P₀.apply {r₁, r₂}) (Q₀.apply {t₃}) := by
  intro P₀ Q₀
  have hnc : ¬ Compatible (P₀.apply {r₁, r₂}) (Q₀.apply {t₃}) := by
    rw [(obsP0_table hr12 hr13 hr23).2.2.2.2.1, (obsQ0_table ht12 ht13 ht23).2.2.2.1,
      v12_not_compatible_iff]
    exact Or.inl ⟨by simp, by simp⟩
  refine ⟨fun hcomp ↦ hnc (compatible_of_areCompatibleObs hcomp
    ((MeasurableSet.singleton r₂).insert r₁) (MeasurableSet.singleton t₃)), hnc⟩

/-- Lexicon equivalences (`sec:lexicon`) realizing each extrinsic formula `p₀..p₁₁` as
`IsSynonymous g12 .vN` with explicit intrinsic events of `obsP0` and `obsQ0`. -/
theorem v12_lexicon {r₁ r₂ r₃ t₁ t₂ t₃ : ℝ}
    (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃) (hr23 : r₂ ≠ r₃)
    (ht12 : t₁ ≠ t₂) (ht13 : t₁ ≠ t₃) (ht23 : t₂ ≠ t₃) :
    let P₀ := obsP0 r₁ r₂ r₃ hr12 hr13 hr23
    let Q₀ := obsQ0 t₁ t₂ t₃ ht12 ht13 ht23
    (IsSynonymous g12 .v0 ⟨P₀, ∅, MeasurableSet.empty⟩ ∧
      IsSynonymous g12 .v0 ⟨Q₀, ∅, MeasurableSet.empty⟩) ∧
    (IsSynonymous g12 .v1 ⟨P₀, {r₁, r₂, r₃},
        ((MeasurableSet.singleton r₃).insert r₂).insert r₁⟩ ∧
      IsSynonymous g12 .v1 ⟨Q₀, {t₁, t₂, t₃},
        ((MeasurableSet.singleton t₃).insert t₂).insert t₁⟩) ∧
    IsSynonymous g12 .v2 ⟨P₀, {r₁, r₂}, (MeasurableSet.singleton r₂).insert r₁⟩ ∧
    IsSynonymous g12 .v3 ⟨P₀, {r₃}, MeasurableSet.singleton r₃⟩ ∧
    IsSynonymous g12 .v4 ⟨P₀, {r₂, r₃}, (MeasurableSet.singleton r₃).insert r₂⟩ ∧
    IsSynonymous g12 .v5 ⟨P₀, {r₁}, MeasurableSet.singleton r₁⟩ ∧
    (IsSynonymous g12 .v6 ⟨P₀, {r₁, r₃}, (MeasurableSet.singleton r₃).insert r₁⟩ ∧
      IsSynonymous g12 .v6 ⟨Q₀, {t₁, t₃}, (MeasurableSet.singleton t₃).insert t₁⟩) ∧
    (IsSynonymous g12 .v7 ⟨P₀, {r₂}, MeasurableSet.singleton r₂⟩ ∧
      IsSynonymous g12 .v7 ⟨Q₀, {t₂}, MeasurableSet.singleton t₂⟩) ∧
    IsSynonymous g12 .v8 ⟨Q₀, {t₁, t₂}, (MeasurableSet.singleton t₂).insert t₁⟩ ∧
    IsSynonymous g12 .v9 ⟨Q₀, {t₃}, MeasurableSet.singleton t₃⟩ ∧
    IsSynonymous g12 .v10 ⟨Q₀, {t₂, t₃}, (MeasurableSet.singleton t₃).insert t₂⟩ ∧
    IsSynonymous g12 .v11 ⟨Q₀, {t₁}, MeasurableSet.singleton t₁⟩ := by
  have hp := obsP0_table hr12 hr13 hr23; have hq := obsQ0_table ht12 ht13 ht23
  simp only [isSynonymous_iff, g12_apply, gHat_apply]
  exact ⟨⟨hp.1.symm, hq.1.symm⟩, ⟨hp.2.2.2.2.2.2.2.symm, hq.2.2.2.2.2.2.2.symm⟩,
    hp.2.2.2.2.1.symm, hp.2.2.2.1.symm, hp.2.2.2.2.2.2.1.symm, hp.2.1.symm,
    ⟨hp.2.2.2.2.2.1.symm, hq.2.2.2.2.2.1.symm⟩, ⟨hp.2.2.1.symm, hq.2.2.1.symm⟩,
    hq.2.2.2.2.1.symm, hq.2.2.2.1.symm, hq.2.2.2.2.2.2.1.symm, hq.2.1.symm⟩

/-- Verification that sample macroscopic axioms `(A1)`–`(A8)` belong to `inducedAxioms g12`
(`macw`). -/
theorem v12_macroscopic_axioms :
    .neg (.var V12.v0) ∈ inducedAxioms g12 ∧ .var V12.v1 ∈ inducedAxioms g12 ∧
    imp (.var V12.v5) (.var V12.v2) ∈ inducedAxioms g12 ∧
    imp (.var V12.v5) (.neg (.var V12.v3)) ∈ inducedAxioms g12 ∧
    imp (.var V12.v3) (.var V12.v4) ∈ inducedAxioms g12 ∧
    imp (.var V12.v8) (.neg (.var V12.v9)) ∈ inducedAxioms g12 ∧
    imp (.var V12.v9) (.var V12.v10) ∈ inducedAxioms g12 ∧
    imp (.var V12.v11) (.neg (.var V12.v10)) ∈ inducedAxioms g12 := by
  simp only [mem_inducedAxioms_iff]
  exact ⟨InducedAxiom.g2 (g := g12) rfl, InducedAxiom.g1 (g := g12) rfl,
    InducedAxiom.g3 (g := g12) ((v12_le_iff _ _).mpr (by decide)),
    InducedAxiom.g4 (g := g12) ((v12_orthogonal_iff .v5 .v3).mpr (by decide)),
    InducedAxiom.g3 (g := g12) ((v12_le_iff _ _).mpr (by decide)),
    InducedAxiom.g4 (g := g12) ((v12_orthogonal_iff .v8 .v9).mpr (by decide)),
    InducedAxiom.g3 (g := g12) ((v12_le_iff _ _).mpr (by decide)),
    InducedAxiom.g4 (g := g12) ((v12_orthogonal_iff .v11 .v10).mpr (by decide))⟩

/-! ### 2. Intrinsic Lift, Outcomes, Pointer Sets, and Model Counts (§13, App. C) -/

/-- Intrinsic-language lift `{φ | gHat φ ∈ M}` of a subset `M : Set V12`. -/
noncomputable def v12Intrinsic (M : Set V12) : Set (IntrinsicFormula V12) :=
  {φ | gHat φ ∈ M}

/-- Definitional expansion of `v12Intrinsic`. -/
theorem v12Intrinsic_def (M : Set V12) : v12Intrinsic M = {φ | gHat φ ∈ M} := by rfl

/-- Membership characterization of `v12Intrinsic`. -/
@[simp, grind =]
theorem mem_v12Intrinsic_iff {M : Set V12} {φ : IntrinsicFormula V12} :
    φ ∈ v12Intrinsic M ↔ gHat φ ∈ M := Iff.rfl

/-- Every model `M` of `T12` lifts to a model `v12Intrinsic M` of `inducedTheory gHat`. -/
theorem isModel_v12Intrinsic {M : Set V12} (hM : IsModel M T12) :
    IsModel (v12Intrinsic M) (inducedTheory (gHat (V := V12))) := by
  rw [isModel_inducedTheory_iff_inducedAxioms, isModel_iff]
  intro ψ hψ
  rcases mem_inducedAxioms_iff.mp hψ with
    @⟨φ, htop⟩ | @⟨φ, hbot⟩ | @⟨φ, χ, hle⟩ | @⟨φ, χ, horth⟩
  · have hev := hM.eval_eq_true
      (subset_inducedTheory g12 (mem_inducedAxioms_iff.mpr (InducedAxiom.g1 (g := g12) htop)))
    simpa using hev
  · have hev := hM.eval_eq_true
      (subset_inducedTheory g12 (mem_inducedAxioms_iff.mpr (InducedAxiom.g2 (g := g12) hbot)))
    simpa using hev
  · have hev := hM.eval_eq_true
      (subset_inducedTheory g12 (mem_inducedAxioms_iff.mpr (InducedAxiom.g3 (g := g12) hle)))
    simpa using hev
  · have hev := hM.eval_eq_true
      (subset_inducedTheory g12 (mem_inducedAxioms_iff.mpr (InducedAxiom.g4 (g := g12) horth)))
    simpa using hev

/-- `modelPointerSet g12 M P` coincides with `pointerSet (v12Intrinsic M) P`. -/
theorem modelPointerSet_g12_eq_pointerSet (M : Set V12) (P : Observable V12) :
    modelPointerSet g12 M P = pointerSet (v12Intrinsic M) P := by
  ext r; simp only [mem_modelPointerSet_iff, mem_pointerSet_iff, mem_v12Intrinsic_iff, gHat_apply]
  exact ⟨fun h E hE hmem ↦ h E hE ⟨P.apply E, hmem, rfl⟩,
    fun h E hE ⟨q, hqM, hqeq⟩ ↦ h E hE (by rwa [← hqeq, g12_apply])⟩

/-- `Outloc g12 M P` coincides with `outlocIntrinsic (v12Intrinsic M) P`. -/
theorem outloc_g12_eq_outlocIntrinsic (M : Set V12) (P : Observable V12) :
    Outloc g12 M P = outlocIntrinsic (v12Intrinsic M) P := by
  ext a
  simp only [mem_outloc_iff, mem_outlocIntrinsic_iff, mem_obsPart_iff, mem_v12Intrinsic_iff,
    gHat_apply]
  refine and_congr_right fun _ ↦ ⟨fun h x ⟨E, hE, hmem, hPE⟩ ↦ ?_, fun h E hE ⟨q, hqM, hqeq⟩ ↦ ?_⟩
  · exact hPE ▸ h E hE ⟨P.apply E, hmem, rfl⟩
  · exact h (P.apply E) ⟨E, hE, by rwa [← hqeq, g12_apply], rfl⟩

/-- `IsActualizable (v12Intrinsic M) P` holds iff `Outloc g12 M P` is nonempty. -/
theorem isActualizable_v12Intrinsic_iff {M : Set V12} (hM : IsModel M T12) (P : Observable V12) :
    IsActualizable (v12Intrinsic M) P ↔ (Outloc g12 M P).Nonempty := by
  rw [isActualizable_iff_outloc_nonempty v12_isAtomicPBA (isModel_v12Intrinsic hM) P,
    outloc_g12_eq_outlocIntrinsic]

/-- `IsSharp (v12Intrinsic M) P` holds iff `(Outloc g12 M P).ncard = 1`. -/
theorem isSharp_v12Intrinsic_iff {M : Set V12} (hM : IsModel M T12) (P : Observable V12) :
    IsSharp (v12Intrinsic M) P ↔ (Outloc g12 M P).ncard = 1 := by
  rw [isSharp_iff, pointerSet_ncard_eq_outlocIntrinsic_ncard v12_isAtomicPBA
    (isModel_v12Intrinsic hM) P, outloc_g12_eq_outlocIntrinsic]

/-- `uncertainty (v12Intrinsic M) P` equals `(Outloc g12 M P).ncard - 1`. -/
theorem uncertainty_v12Intrinsic_eq {M : Set V12} (hM : IsModel M T12) (P : Observable V12) :
    uncertainty (v12Intrinsic M) P = (Outloc g12 M P).ncard - 1 := by
  rw [uncertainty_eq_outloc_ncard_sub_one v12_isAtomicPBA (isModel_v12Intrinsic hM) P,
    outloc_g12_eq_outlocIntrinsic]

private theorem outloc_eq_of_mem_component {M B F : Set V12} {P : Observable V12}
    (hF : (P.frame : Set V12) = F) (hB : ∀ E, MeasurableSet E → P.apply E ∈ B)
    (hsurj : ∀ x ∈ B, ∃ E : Set ℝ, MeasurableSet E ∧ P.apply E = x) :
    Outloc g12 M P = {a ∈ F | ∀ x ∈ M ∩ B, ¬ Orthogonal a x} := by
  ext a; simp only [mem_outloc_iff, hF, Set.mem_ofPred_eq, Set.mem_inter_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x ⟨hxM, hxB⟩ ↦ ?_, fun h E hE ⟨q, hqM, hqeq⟩ ↦ ?_⟩
  · obtain ⟨E, hE, rfl⟩ := hsurj x hxB
    exact h E hE ⟨P.apply E, hxM, rfl⟩
  · have hq' : P.apply E ∈ M := by rwa [← hqeq, g12_apply]
    exact h (P.apply E) ⟨hq', hB E hE⟩

/-- Explicit component-intersection characterization of `Outloc g12 M (obsP0 ...)`. -/
theorem outloc_obsP0_eq (M : Set V12) {r₁ r₂ r₃ : ℝ}
    (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃) (hr23 : r₂ ≠ r₃) :
    Outloc g12 M (obsP0 r₁ r₂ r₃ hr12 hr13 hr23) =
      {a ∈ v12E1 | ∀ x ∈ M ∩ v12B1, ¬ Orthogonal a x} :=
  outloc_eq_of_mem_component (obsP0_frame r₁ r₂ r₃ hr12 hr13 hr23)
    (fun E _ ↦ obsP0_apply_mem_v12B1 r₁ r₂ r₃ hr12 hr13 hr23 E) fun x hx ↦ by
      have hp := obsP0_table hr12 hr13 hr23
      rw [v12B1_def] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨∅, MeasurableSet.empty, hp.1⟩
      · exact ⟨{r₁, r₂, r₃}, ((MeasurableSet.singleton r₃).insert r₂).insert r₁, hp.2.2.2.2.2.2.2⟩
      · exact ⟨{r₁, r₂}, (MeasurableSet.singleton r₂).insert r₁, hp.2.2.2.2.1⟩
      · exact ⟨{r₃}, MeasurableSet.singleton r₃, hp.2.2.2.1⟩
      · exact ⟨{r₂, r₃}, (MeasurableSet.singleton r₃).insert r₂, hp.2.2.2.2.2.2.1⟩
      · exact ⟨{r₁}, MeasurableSet.singleton r₁, hp.2.1⟩
      · exact ⟨{r₁, r₃}, (MeasurableSet.singleton r₃).insert r₁, hp.2.2.2.2.2.1⟩
      · exact ⟨{r₂}, MeasurableSet.singleton r₂, hp.2.2.1⟩

/-- Explicit component-intersection characterization of `Outloc g12 M (obsQ0 ...)`. -/
theorem outloc_obsQ0_eq (M : Set V12) {t₁ t₂ t₃ : ℝ}
    (ht12 : t₁ ≠ t₂) (ht13 : t₁ ≠ t₃) (ht23 : t₂ ≠ t₃) :
    Outloc g12 M (obsQ0 t₁ t₂ t₃ ht12 ht13 ht23) =
      {a ∈ v12E2 | ∀ x ∈ M ∩ v12B2, ¬ Orthogonal a x} :=
  outloc_eq_of_mem_component (obsQ0_frame t₁ t₂ t₃ ht12 ht13 ht23)
    (fun E _ ↦ obsQ0_apply_mem_v12B2 t₁ t₂ t₃ ht12 ht13 ht23 E) fun x hx ↦ by
      have hq := obsQ0_table ht12 ht13 ht23
      rw [v12B2_def] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨∅, MeasurableSet.empty, hq.1⟩
      · exact ⟨{t₁, t₂, t₃}, ((MeasurableSet.singleton t₃).insert t₂).insert t₁, hq.2.2.2.2.2.2.2⟩
      · exact ⟨{t₁, t₃}, (MeasurableSet.singleton t₃).insert t₁, hq.2.2.2.2.2.1⟩
      · exact ⟨{t₂}, MeasurableSet.singleton t₂, hq.2.2.1⟩
      · exact ⟨{t₁, t₂}, (MeasurableSet.singleton t₂).insert t₁, hq.2.2.2.2.1⟩
      · exact ⟨{t₃}, MeasurableSet.singleton t₃, hq.2.2.2.1⟩
      · exact ⟨{t₂, t₃}, (MeasurableSet.singleton t₃).insert t₂, hq.2.2.2.2.2.2.1⟩
      · exact ⟨{t₁}, MeasurableSet.singleton t₁, hq.2.1⟩

/-- Dispersion-freeness on `V12` relative to `g12` is equivalent to modeling `T12` and meeting
both `v12E1` and `v12E2` in a singleton. -/
theorem isDispersionFree_v12_iff (M : Set V12) :
    IsDispersionFree V12 g12 M ↔
      IsModel M T12 ∧ (M ∩ v12E1).ncard = 1 ∧ (M ∩ v12E2).ncard = 1 := by
  rw [isDispersionFree_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨h v12E1 ((isPreFrame_v12_iff v12E1).mpr (Or.inl rfl)),
    h v12E2 ((isPreFrame_v12_iff v12E2).mpr (Or.inr rfl))⟩, fun ⟨h1, h2⟩ F hF ↦ ?_⟩
  rcases (isPreFrame_v12_iff F).mp hF with rfl | rfl
  exacts [h1, h2]

/-- The maximal model `v12M511 = {5, 11}*` is dispersion-free for `T12`. -/
theorem v12M511_isDispersionFree : IsDispersionFree V12 g12 v12M511 := by
  refine (isDispersionFree_v12_iff v12M511).mpr
    ⟨(isMaximalModel_iff_def.mp v12M511_isMaximal.2).1, ?_, ?_⟩
  · rw [v12_has_ks_property.2.1, Set.ncard_singleton]
  · rw [v12_has_ks_property.2.2, Set.ncard_singleton]

private def v12OutlocBoolList (F : List V12) (m inB : V12 → Bool) : List V12 :=
  F.filter fun a ↦ allV12List.all fun x ↦ !(m x && inB x) || !(v12OrthBool a x)

private def v12OutglobBoolList (F : List V12) (m : V12 → Bool) : List V12 :=
  F.filter fun a ↦ allV12List.all fun x ↦ !(m x) || !(v12OrthBool a x)

private theorem outloc_eq_list (F : List V12) {M E B : Set V12} (m inB : V12 → Bool)
    (hE : ∀ a, a ∈ E ↔ a ∈ F) (hm : ∀ x, x ∈ M ↔ m x = true)
    (hB : ∀ x, inB x = true ↔ x ∈ B) :
    {a ∈ E | ∀ x ∈ M ∩ B, ¬ Orthogonal a x} = {a | a ∈ v12OutlocBoolList F m inB} := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, v12OutlocBoolList, List.mem_filter, hE a,
    List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', v12_orthogonal_iff]
  refine ⟨fun ⟨haF, h⟩ ↦ ⟨haF, fun x _ ↦ ?_⟩, fun ⟨haF, h⟩ ↦ ⟨haF, fun x ⟨hxM, hxB⟩ ↦ ?_⟩⟩
  · by_cases hmx : m x = true <;> by_cases hBx : inB x = true
    · exact Or.inr (Bool.eq_false_iff.mpr (h x ⟨(hm x).mpr hmx, (hB x).mp hBx⟩))
    · exact Or.inl (Bool.and_eq_false_iff.mpr (Or.inr (Bool.eq_false_iff.mpr hBx)))
    all_goals exact Or.inl (Bool.and_eq_false_iff.mpr (Or.inl (Bool.eq_false_iff.mpr hmx)))
  · have hmx : m x = true := (hm x).mp hxM
    have hBx : inB x = true := (hB x).mpr hxB
    exact Bool.eq_false_iff.mp ((h x (mem_allV12List x)).resolve_left (by simp [hmx, hBx]))

private theorem outglob_eq_list (F : List V12) {M : Set V12} {P : Observable V12} (m : V12 → Bool)
    (hF : ∀ a, a ∈ (P.frame : Set V12) ↔ a ∈ F) (hm : ∀ x, x ∈ M ↔ m x = true) :
    Outglob g12 M P = {a | a ∈ v12OutglobBoolList F m} := by
  ext a
  simp only [mem_outglob_iff, hF a, g12_apply, v12OutglobBoolList, List.mem_filter,
    List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', v12_orthogonal_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨haF, h⟩ ↦ ⟨haF, fun x _ ↦ ?_⟩, fun ⟨haF, h⟩ ↦ ⟨haF, fun x hxM ↦ ?_⟩⟩
  · by_cases hmx : m x = true
    · exact Or.inr (Bool.eq_false_iff.mpr (h x ((hm x).mpr hmx)))
    · exact Or.inl (Bool.eq_false_iff.mpr hmx)
  · exact Bool.eq_false_iff.mp ((h x (mem_allV12List x)).resolve_left
      (by simp [(hm x).mp hxM]))

private theorem modelPointerSet_obsP0_of_outloc {M : Set V12} (hM : IsModel M T12)
    {r₁ r₂ r₃ : ℝ} (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃) (hr23 : r₂ ≠ r₃) {R : Set V12}
    (hR : Outloc g12 M (obsP0 r₁ r₂ r₃ hr12 hr13 hr23) = R) :
    modelPointerSet g12 M (obsP0 r₁ r₂ r₃ hr12 hr13 hr23) =
      {r | (r = r₁ ∧ .v5 ∈ R) ∨ (r = r₂ ∧ .v7 ∈ R) ∨ (r = r₃ ∧ .v3 ∈ R)} := by
  let P₀ := obsP0 r₁ r₂ r₃ hr12 hr13 hr23
  rw [← image_atom_outloc_eq_modelPointerSet v12_isAtomicPBA surjective_g12 hM P₀, hR]
  ext r; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
  constructor
  · rintro ⟨a, haF, haR, rfl⟩
    have haE : a ∈ v12E1 := by rw [← obsP0_frame r₁ r₂ r₃ hr12 hr13 hr23]; exact haF
    rw [v12E1_def] at haE; rcases haE with rfl | rfl | rfl
    · exact Or.inl ⟨obsP0_eig_v5 r₁ r₂ r₃ hr12 hr13 hr23 haF, haR⟩
    · exact Or.inr (Or.inl ⟨obsP0_eig_v7 r₁ r₂ r₃ hr12 hr13 hr23 haF, haR⟩)
    · exact Or.inr (Or.inr ⟨obsP0_eig_v3 r₁ r₂ r₃ hr12 hr13 hr23 haF, haR⟩)
  · rintro (⟨hr, h5⟩ | ⟨hr, h7⟩ | ⟨hr, h3⟩)
    · have hf : V12.v5 ∈ P₀.frame := Finset.mem_coe.mp (by rw [obsP0_frame]; simp [v12E1_def])
      exact ⟨.v5, hf, h5, (obsP0_eig_v5 r₁ r₂ r₃ hr12 hr13 hr23 hf).trans hr.symm⟩
    · have hf : V12.v7 ∈ P₀.frame := Finset.mem_coe.mp (by rw [obsP0_frame]; simp [v12E1_def])
      exact ⟨.v7, hf, h7, (obsP0_eig_v7 r₁ r₂ r₃ hr12 hr13 hr23 hf).trans hr.symm⟩
    · have hf : V12.v3 ∈ P₀.frame := Finset.mem_coe.mp (by rw [obsP0_frame]; simp [v12E1_def])
      exact ⟨.v3, hf, h3, (obsP0_eig_v3 r₁ r₂ r₃ hr12 hr13 hr23 hf).trans hr.symm⟩

private theorem modelPointerSet_obsQ0_of_outloc {M : Set V12} (hM : IsModel M T12)
    {t₁ t₂ t₃ : ℝ} (ht12 : t₁ ≠ t₂) (ht13 : t₁ ≠ t₃) (ht23 : t₂ ≠ t₃) {R : Set V12}
    (hR : Outloc g12 M (obsQ0 t₁ t₂ t₃ ht12 ht13 ht23) = R) :
    modelPointerSet g12 M (obsQ0 t₁ t₂ t₃ ht12 ht13 ht23) =
      {t | (t = t₁ ∧ .v11 ∈ R) ∨ (t = t₂ ∧ .v7 ∈ R) ∨ (t = t₃ ∧ .v9 ∈ R)} := by
  let Q₀ := obsQ0 t₁ t₂ t₃ ht12 ht13 ht23
  rw [← image_atom_outloc_eq_modelPointerSet v12_isAtomicPBA surjective_g12 hM Q₀, hR]
  ext t; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
  constructor
  · rintro ⟨a, haF, haR, rfl⟩
    have haE : a ∈ v12E2 := by rw [← obsQ0_frame t₁ t₂ t₃ ht12 ht13 ht23]; exact haF
    rw [v12E2_def] at haE; rcases haE with rfl | rfl | rfl
    · exact Or.inl ⟨obsQ0_eig_v11 t₁ t₂ t₃ ht12 ht13 ht23 haF, haR⟩
    · exact Or.inr (Or.inl ⟨obsQ0_eig_v7 t₁ t₂ t₃ ht12 ht13 ht23 haF, haR⟩)
    · exact Or.inr (Or.inr ⟨obsQ0_eig_v9 t₁ t₂ t₃ ht12 ht13 ht23 haF, haR⟩)
  · rintro (⟨ht, h11⟩ | ⟨ht, h7⟩ | ⟨ht, h9⟩)
    · have hf : V12.v11 ∈ Q₀.frame := Finset.mem_coe.mp (by rw [obsQ0_frame]; simp [v12E2_def])
      exact ⟨.v11, hf, h11, (obsQ0_eig_v11 t₁ t₂ t₃ ht12 ht13 ht23 hf).trans ht.symm⟩
    · have hf : V12.v7 ∈ Q₀.frame := Finset.mem_coe.mp (by rw [obsQ0_frame]; simp [v12E2_def])
      exact ⟨.v7, hf, h7, (obsQ0_eig_v7 t₁ t₂ t₃ ht12 ht13 ht23 hf).trans ht.symm⟩
    · have hf : V12.v9 ∈ Q₀.frame := Finset.mem_coe.mp (by rw [obsQ0_frame]; simp [v12E2_def])
      exact ⟨.v9, hf, h9, (obsQ0_eig_v9 t₁ t₂ t₃ ht12 ht13 ht23 hf).trans ht.symm⟩

private theorem outloc_obsP0_of_list {M : Set V12} (Lm L : List V12)
    (hm : ∀ x, x ∈ M ↔ x ∈ Lm) (hdec : v12OutlocBoolList [.v5, .v7, .v3] Lm.contains v12InB1 = L)
    {r₁ r₂ r₃ : ℝ} (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃) (hr23 : r₂ ≠ r₃) :
    Outloc g12 M (obsP0 r₁ r₂ r₃ hr12 hr13 hr23) = {x | x ∈ L} := by
  rw [outloc_obsP0_eq M hr12 hr13 hr23, outloc_eq_list [.v5, .v7, .v3] Lm.contains v12InB1
    (fun a ↦ by simp [v12E1_def]) (fun x ↦ (hm x).trans (v12_mem_list_iff_contains Lm x))
    (fun x ↦ (mem_v12B1_iff x).symm), hdec]

private theorem outloc_obsQ0_of_list {M : Set V12} (Lm L : List V12)
    (hm : ∀ x, x ∈ M ↔ x ∈ Lm)
    (hdec : v12OutlocBoolList [.v11, .v7, .v9] Lm.contains v12InB2 = L)
    {t₁ t₂ t₃ : ℝ} (ht12 : t₁ ≠ t₂) (ht13 : t₁ ≠ t₃) (ht23 : t₂ ≠ t₃) :
    Outloc g12 M (obsQ0 t₁ t₂ t₃ ht12 ht13 ht23) = {x | x ∈ L} := by
  rw [outloc_obsQ0_eq M ht12 ht13 ht23, outloc_eq_list [.v11, .v7, .v9] Lm.contains v12InB2
    (fun a ↦ by simp [v12E2_def]) (fun x ↦ (hm x).trans (v12_mem_list_iff_contains Lm x))
    (fun x ↦ (mem_v12B2_iff x).symm), hdec]

/-- Remark `rem:empty-pointer`: `{2, 4, 6}* = {1, 2, 4, 6}` leaves `P₀` non-actualizable (empty
pointer), while `{1, 2, 6, 8}` makes both `P₀` and `Q₀` sharp without being dispersion-free. -/
theorem v12_empty_pointer_and_sharp_non_dispfree :
    let M_empty := clusterStar g12 {.v2, .v4, .v6}
    let M_sharp : Set V12 := {.v1, .v2, .v6, .v8}
    (M_empty = ({.v1, .v2, .v4, .v6} : Set V12) ∧ IsModel M_empty T12 ∧
      ∀ {r₁ r₂ r₃ : ℝ} (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃) (hr23 : r₂ ≠ r₃),
        let P₀ := obsP0 r₁ r₂ r₃ hr12 hr13 hr23
        ¬ IsActualizable (v12Intrinsic M_empty) P₀ ∧
        modelPointerSet g12 M_empty P₀ = ∅ ∧
        Outloc g12 M_empty P₀ = ∅) ∧
    (IsModel M_sharp T12 ∧ ¬ IsDispersionFree V12 g12 M_sharp ∧
      M_sharp ∩ v12E1 = ∅ ∧ M_sharp ∩ v12E2 = ∅ ∧
      ∀ {r₁ r₂ r₃ t₁ t₂ t₃ : ℝ}
        (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃) (hr23 : r₂ ≠ r₃)
        (ht12 : t₁ ≠ t₂) (ht13 : t₁ ≠ t₃) (ht23 : t₂ ≠ t₃),
        let P₀ := obsP0 r₁ r₂ r₃ hr12 hr13 hr23
        let Q₀ := obsQ0 t₁ t₂ t₃ ht12 ht13 ht23
        Outloc g12 M_sharp P₀ = {.v5} ∧ Outloc g12 M_sharp Q₀ = {.v11} ∧
        IsSharp (v12Intrinsic M_sharp) P₀ ∧ IsSharp (v12Intrinsic M_sharp) Q₀ ∧
        modelPointerSet g12 M_sharp P₀ = {r₁} ∧ modelPointerSet g12 M_sharp Q₀ = {t₁}) := by
  obtain ⟨hC1, hs1⟩ := v12_isCluster_and_star_of_list {.v2, .v4, .v6} {.v1, .v2, .v4, .v6}
    [.v2, .v4, .v6] [.v1, .v2, .v4, .v6] (fun _ ↦ by simp) (fun _ ↦ by simp)
    (by decide) (by decide)
  obtain ⟨hC2, hs2⟩ := v12_isCluster_and_star_of_list {.v1, .v2, .v6, .v8} {.v1, .v2, .v6, .v8}
    [.v1, .v2, .v6, .v8] [.v1, .v2, .v6, .v8] (fun _ ↦ by simp) (fun _ ↦ by simp)
    (by decide) (by decide)
  have hM1 : IsModel ({.v1, .v2, .v4, .v6} : Set V12) T12 := hs1 ▸ hC1.isModel_clusterStar
  have hM2 : IsModel ({.v1, .v2, .v6, .v8} : Set V12) T12 := hs2 ▸ hC2.isModel_clusterStar
  have he1 : ({.v1, .v2, .v6, .v8} : Set V12) ∩ v12E1 = ∅ := by
    ext x; cases x <;> simp [v12E1_def]
  have he2 : ({.v1, .v2, .v6, .v8} : Set V12) ∩ v12E2 = ∅ := by
    ext x; cases x <;> simp [v12E2_def]
  refine ⟨⟨hs1, hC1.isModel_clusterStar, fun {r₁ r₂ r₃} hr12 hr13 hr23 ↦ ?_⟩,
    ⟨hM2, fun hdf ↦ (by
      have h1 := ((isDispersionFree_v12_iff _).mp hdf).2.1
      rw [he1, Set.ncard_empty] at h1; cases h1), he1, he2,
    fun {r₁ r₂ r₃ t₁ t₂ t₃} hr12 hr13 hr23 ht12 ht13 ht23 ↦ ?_⟩⟩
  · have ho1 : Outloc g12 (clusterStar g12 {.v2, .v4, .v6}) (obsP0 r₁ r₂ r₃ hr12 hr13 hr23) =
        ∅ := by
      rw [hs1, outloc_obsP0_of_list [.v1, .v2, .v4, .v6] [] (fun _ ↦ by simp) (by decide)
        hr12 hr13 hr23]
      ext x; simp
    refine ⟨?_, ?_, ho1⟩
    · rw [isActualizable_v12Intrinsic_iff (hC1.isModel_clusterStar) _, ho1]; simp
    · rw [modelPointerSet_obsP0_of_outloc (hC1.isModel_clusterStar) hr12 hr13 hr23 ho1]; simp
  · have ho21 : Outloc g12 ({.v1, .v2, .v6, .v8} : Set V12) (obsP0 r₁ r₂ r₃ hr12 hr13 hr23) =
        {.v5} := by
      rw [outloc_obsP0_of_list [.v1, .v2, .v6, .v8] [.v5] (fun _ ↦ by simp) (by decide)
        hr12 hr13 hr23]
      ext x; simp
    have ho22 : Outloc g12 ({.v1, .v2, .v6, .v8} : Set V12) (obsQ0 t₁ t₂ t₃ ht12 ht13 ht23) =
        {.v11} := by
      rw [outloc_obsQ0_of_list [.v1, .v2, .v6, .v8] [.v11] (fun _ ↦ by simp) (by decide)
        ht12 ht13 ht23]
      ext x; simp
    refine ⟨ho21, ho22, ?_, ?_, ?_, ?_⟩
    · rw [isSharp_v12Intrinsic_iff hM2, ho21, Set.ncard_singleton]
    · rw [isSharp_v12Intrinsic_iff hM2, ho22, Set.ncard_singleton]
    · rw [modelPointerSet_obsP0_of_outloc hM2 hr12 hr13 hr23 ho21]; ext x; simp
    · rw [modelPointerSet_obsQ0_of_outloc hM2 ht12 ht13 ht23 ho22]; ext x; simp

/-! #### Exact Finite Model Enumeration (`53`, `5`, `18`, `11`) via `3⁵ = 243` Candidates -/

private abbrev Cand5 := Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3
private def pairChoice (a b : V12) (c : Fin 3) (x : V12) : Bool :=
  (decide (x = a) && (c == 1)) || (decide (x = b) && (c == 2))
private def candModelFun (t : Cand5) (x : V12) : Bool :=
  decide (x = .v1) || pairChoice .v2 .v3 t.1 x || pairChoice .v4 .v5 t.2.1 x ||
  pairChoice .v6 .v7 t.2.2.1 x || pairChoice .v8 .v9 t.2.2.2.1 x ||
  pairChoice .v10 .v11 t.2.2.2.2 x
private def isV12ModelFunBool (m : V12 → Bool) : Bool :=
  m .v1 && !(m .v0) &&
  (allV12List.all fun x ↦ allV12List.all fun y ↦ !(m x && v12LeBool x y) || m y) &&
  (allV12List.all fun x ↦ allV12List.all fun y ↦ !(m x && m y) || !(v12OrthBool x y))
private def candToFinset (t : Cand5) : Finset V12 :=
  Finset.univ.filter fun x ↦ candModelFun t x = true
private def sliceTuples (c1 c2 : Fin 3) : List Cand5 :=
  (List.finRange 3).flatMap fun c3 ↦ (List.finRange 3).flatMap fun c4 ↦
  (List.finRange 3).map fun c5 ↦ (c1, c2, c3, c4, c5)
private def allCandTuples : List Cand5 :=
  (List.finRange 3).flatMap fun c1 ↦ (List.finRange 3).flatMap fun c2 ↦ sliceTuples c1 c2
private theorem mem_allCandTuples (t : Cand5) : t ∈ allCandTuples := by
  rcases t with ⟨c1, c2, c3, c4, c5⟩; simp [allCandTuples, sliceTuples]

private theorem candModelFun_injective : Function.Injective candToFinset := by
  intro ⟨a1, b1, c1, d1, e1⟩ ⟨a2, b2, c2, d2, e2⟩ h
  have hmem (x : V12) : candModelFun (a1, b1, c1, d1, e1) x =
      candModelFun (a2, b2, c2, d2, e2) x := by
    have hx := Finset.ext_iff.mp h x
    simp only [candToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    cases hb1 : candModelFun _ x <;> cases hb2 : candModelFun _ x <;> simp_all
  have f3 : ∀ a b : Fin 3, (a == 1) = (b == 1) → (a == 2) = (b == 2) → a = b := by decide
  simp only [candModelFun, pairChoice] at hmem
  exact Prod.ext (f3 _ _ (by simpa using hmem .v2) (by simpa using hmem .v3))
    (Prod.ext (f3 _ _ (by simpa using hmem .v4) (by simpa using hmem .v5))
      (Prod.ext (f3 _ _ (by simpa using hmem .v6) (by simpa using hmem .v7))
        (Prod.ext (f3 _ _ (by simpa using hmem .v8) (by simpa using hmem .v9))
          (f3 _ _ (by simpa using hmem .v10) (by simpa using hmem .v11)))))

private theorem isModel_T12_iff_bool (M : Finset V12) :
    IsModel (M : Set V12) T12 ↔ isV12ModelFunBool (fun x ↦ decide (x ∈ M)) = true := by
  rw [isModel_inducedTheory_iff_inducedAxioms, isModel_iff]
  simp only [isV12ModelFunBool, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    Bool.or_eq_true]
  constructor
  · intro hM
    have hv1 : V12.v1 ∈ M := by
      simpa using hM (.var .v1) (mem_inducedAxioms_iff.mpr (InducedAxiom.g1 (g := g12) rfl))
    have hv0 : V12.v0 ∉ M := by
      simpa using hM (.neg (.var .v0))
        (mem_inducedAxioms_iff.mpr (InducedAxiom.g2 (g := g12) rfl))
    refine ⟨⟨⟨decide_eq_true hv1, decide_eq_false hv0⟩, fun x _ y _ ↦ ?_⟩, fun x _ y _ ↦ ?_⟩
    · by_cases hx : x ∈ M <;> by_cases hxy : v12LeBool x y = true <;> simp [hx, hxy]
      simpa [hx] using hM (imp (.var x) (.var y))
        (mem_inducedAxioms_iff.mpr (InducedAxiom.g3 (g := g12) ((v12_le_iff x y).mpr hxy)))
    · by_cases hx : x ∈ M <;> by_cases hy : y ∈ M
      · right; by_contra ho
        have hi := hM (imp (.var x) (.neg (.var y))) (mem_inducedAxioms_iff.mpr
          (InducedAxiom.g4 (g := g12) ((v12_orthogonal_iff x y).mpr (by
            cases hb : v12OrthBool x y <;> simp_all))))
        simp [hx, hy] at hi
      all_goals simp [hx, hy]
  · rintro ⟨⟨⟨hv1, hv0⟩, hup⟩, horth⟩ φ hφ
    rcases mem_inducedAxioms_iff.mp hφ with
      @⟨p, rfl⟩ | @⟨p, rfl⟩ | @⟨p, q, hle⟩ | @⟨p, q, hperp⟩
    · simpa using decide_eq_true_iff.mp hv1
    · simpa using of_decide_eq_false hv0
    · simp only [eval_imp, eval_var, Bool.or_eq_true, Bool.not_eq_true']
      by_cases hp : p ∈ M
      · have h := hup p (mem_allV12List p) q (mem_allV12List q)
        rw [decide_eq_true hp, (v12_le_iff p q).mp hle] at h
        exact Or.inr ((charVal_eq_true_iff _ _).mpr (decide_eq_true_eq.mp (by simpa using h)))
      · exact Or.inl ((charVal_eq_false_iff _ _).mpr hp)
    · simp only [eval_imp, eval_var, eval_neg, Bool.or_eq_true, Bool.not_eq_true']
      by_cases hp : p ∈ M
      · have h := horth p (mem_allV12List p) q (mem_allV12List q)
        rw [decide_eq_true hp, (v12_orthogonal_iff p q).mp hperp] at h
        exact Or.inr ((charVal_eq_false_iff _ _).mpr (of_decide_eq_false (by simpa using h)))
      · exact Or.inl ((charVal_eq_false_iff _ _).mpr hp)

private theorem exists_cand_of_isModel {M : Finset V12} (hM : IsModel (M : Set V12) T12) :
    ∃ t : Cand5, candToFinset t = M := by
  have hb := (isModel_T12_iff_bool M).mp hM
  simp only [isV12ModelFunBool, Bool.and_eq_true, Bool.not_eq_true'] at hb
  have hv1 : V12.v1 ∈ M := decide_eq_true_iff.mp hb.1.1.1
  have hv0 : V12.v0 ∉ M := of_decide_eq_false hb.1.1.2
  have hpair (a : V12) (hab : a ∈ M ∧ aᶜ ∈ M) : False := by
    have h :=
      List.all_eq_true.mp (List.all_eq_true.mp hb.2 a (mem_allV12List a)) aᶜ (mem_allV12List aᶜ)
    have ho : v12OrthBool a aᶜ = true := by
      rw [v12_compl_eq]; cases a <;> decide
    rw [decide_eq_true hab.1, decide_eq_true hab.2, ho] at h; cases h
  let pick (a b : V12) : Fin 3 := if a ∈ M then 1 else if b ∈ M then 2 else 0
  have hp1 {a b : V12} : pick a b = 1 ↔ a ∈ M := by
    dsimp only [pick]; by_cases ha : a ∈ M <;> by_cases hbm : b ∈ M <;> simp [ha, hbm]
  have hp2 (a b : V12) (hba : v12Compl a = b) : pick a b = 2 ↔ b ∈ M := by
    subst hba; dsimp only [pick]; by_cases ha : a ∈ M <;> by_cases hbm : v12Compl a ∈ M
    exacts [False.elim (hpair a ⟨ha, hbm⟩), by simp [ha, hbm], by simp [ha, hbm],
      by simp [ha, hbm]]
  refine ⟨(pick .v2 .v3, pick .v4 .v5, pick .v6 .v7, pick .v8 .v9, pick .v10 .v11), ?_⟩
  ext x; simp only [candToFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  cases x <;> simp only [candModelFun, pairChoice, reduceCtorEq, decide_false, decide_true,
    Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false, beq_iff_eq]
  exacts [iff_of_false id hv0, iff_of_true trivial hv1, hp1, hp2 .v2 .v3 rfl,
    hp1, hp2 .v4 .v5 rfl, hp1, hp2 .v6 .v7 rfl, hp1, hp2 .v8 .v9 rfl, hp1, hp2 .v10 .v11 rfl]

private def v12PredAll (t : Cand5) : Bool := isV12ModelFunBool (candModelFun t)
private def v12PredDisp (t : Cand5) : Bool :=
  v12PredAll t && (candModelFun t .v5 || candModelFun t .v7 || candModelFun t .v3) &&
  (candModelFun t .v11 || candModelFun t .v7 || candModelFun t .v9)
private def v12PredSharp (t : Cand5) : Bool :=
  v12PredAll t &&
  decide ((v12OutlocBoolList [.v5, .v7, .v3] (candModelFun t) v12InB1).length = 1) &&
  decide ((v12OutlocBoolList [.v11, .v7, .v9] (candModelFun t) v12InB2).length = 1)
private def v12PredEmpty (t : Cand5) : Bool :=
  v12PredAll t &&
  (decide ((v12OutlocBoolList [.v5, .v7, .v3] (candModelFun t) v12InB1).length = 0) ||
   decide ((v12OutlocBoolList [.v11, .v7, .v9] (candModelFun t) v12InB2).length = 0))
private def sliceCount (p : Cand5 → Bool) (c1 c2 : Fin 3) : Nat := (sliceTuples c1 c2).countP p
private def sliceTuple (c1 c2 : Fin 3) : Nat × Nat × Nat × Nat :=
  (sliceCount v12PredAll c1 c2, sliceCount v12PredDisp c1 c2,
   sliceCount v12PredSharp c1 c2, sliceCount v12PredEmpty c1 c2)

private theorem allCandTuples_nodup : allCandTuples.Nodup := by
  have h1 : ∀ c1 c2 : Fin 3, (sliceTuples c1 c2).Nodup := by decide
  rw [allCandTuples, List.nodup_flatMap]
  refine ⟨fun c1 _ ↦ List.nodup_flatMap.mpr ⟨fun c2 _ ↦ h1 c1 c2,
      (List.nodup_finRange 3).pairwise_of_forall_ne fun c2 _ c2' _ hne t ht1 ht2 ↦ ?_⟩,
    (List.nodup_finRange 3).pairwise_of_forall_ne fun c1 _ c1' _ hne t ht1 ht2 ↦ ?_⟩
  · simp only [sliceTuples, List.mem_flatMap, List.mem_map] at ht1 ht2
    obtain ⟨_, _, _, _, _, _, rfl⟩ := ht1; obtain ⟨_, _, _, _, _, _, heq⟩ := ht2
    exact hne (congrArg (fun x : Cand5 ↦ x.2.1) heq).symm
  · simp only [List.mem_flatMap, sliceTuples, List.mem_map] at ht1 ht2
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := ht1; obtain ⟨_, _, _, _, _, _, _, _, heq⟩ := ht2
    exact hne (congrArg (fun x : Cand5 ↦ x.1) heq).symm

private theorem v12ModelCands_counts :
    allCandTuples.countP v12PredAll = 53 ∧ allCandTuples.countP v12PredDisp = 5 ∧
    allCandTuples.countP v12PredSharp = 18 ∧ allCandTuples.countP v12PredEmpty = 11 := by
  have h1 (c1 c2 : Fin 3) : sliceTuple c1 c2 = match c1, c2 with
      | 0, 0 => (10, 0, 0, 1) | 0, 1 => (10, 0, 4, 1) | 0, 2 => (0, 0, 0, 0)
      | 1, 0 => (10, 0, 4, 1) | 1, 1 => (11, 1, 2, 6) | 1, 2 => (6, 2, 4, 1)
      | 2, 0 => (0, 0, 0, 0)  | 2, 1 => (6, 2, 4, 1)  | 2, 2 => (0, 0, 0, 0) := by
    fin_cases c1 <;> fin_cases c2 <;> decide
  have hs (p : Cand5 → Bool) (f : Nat × Nat × Nat × Nat → Nat)
      (hf : ∀ c1 c2, sliceCount p c1 c2 = f (sliceTuple c1 c2)) :
      allCandTuples.countP p = ((List.finRange 3).map fun c1 ↦
        ((List.finRange 3).map fun c2 ↦ f (sliceTuple c1 c2)).sum).sum := by
    have hsc (c1 c2 : Fin 3) : (sliceTuples c1 c2).countP p = f (sliceTuple c1 c2) := hf c1 c2
    simp only [allCandTuples, List.countP_flatMap, Function.comp_def, hsc]
  rw [hs v12PredAll (·.1) (fun _ _ ↦ rfl), hs v12PredDisp (·.2.1) (fun _ _ ↦ rfl),
    hs v12PredSharp (·.2.2.1) (fun _ _ ↦ rfl), hs v12PredEmpty (·.2.2.2) (fun _ _ ↦ rfl)]
  simp only [h1]; decide

/-- The computable finite set of all models of `𝒯₁₂`. -/
def v12Models : Finset (Finset V12) :=
  Finset.univ.filter fun M ↦ isV12ModelFunBool (fun x ↦ decide (x ∈ M)) = true

/-- Membership in `v12Models` is equivalent to `IsModel (M : Set V12) T12`. -/
@[simp, grind =]
theorem mem_v12Models_iff (M : Finset V12) : M ∈ v12Models ↔ IsModel (M : Set V12) T12 := by
  rw [v12Models, Finset.mem_filter, isModel_T12_iff_bool]; simp

private def v12ModelCands : List Cand5 := allCandTuples.filter v12PredAll
private theorem v12Models_eq_image : v12Models = (v12ModelCands.toFinset).image candToFinset := by
  ext M
  simp only [mem_v12Models_iff, Finset.mem_image, List.mem_toFinset, v12ModelCands,
    List.mem_filter, v12PredAll]
  refine ⟨fun hM ↦ ?_, fun ⟨t, ⟨_, hmod⟩, ht⟩ ↦ ?_⟩
  · obtain ⟨t, ht⟩ := exists_cand_of_isModel hM
    have hfun : (fun x ↦ decide (x ∈ M)) = candModelFun t := by
      funext x; rw [← ht]; simp [candToFinset]
    exact ⟨t, ⟨mem_allCandTuples t, hfun ▸ (isModel_T12_iff_bool M).mp hM⟩, ht⟩
  · subst ht; rw [isModel_T12_iff_bool]
    rwa [show (fun x ↦ decide (x ∈ candToFinset t)) = candModelFun t from
      funext fun x ↦ by simp [candToFinset]]

private theorem isModel_candToFinset_of_pred {t : Cand5} (ht : v12PredAll t = true) :
    IsModel (candToFinset t : Set V12) T12 := by
  rw [isModel_T12_iff_bool]
  rwa [show (fun x ↦ decide (x ∈ candToFinset t)) = candModelFun t from
    funext fun x ↦ by simp [candToFinset]]

private theorem outloc_cand_card {F : List V12} (hFnd : F.Nodup) {E B : Set V12}
    (hE : ∀ a, a ∈ E ↔ a ∈ F) (inB : V12 → Bool) (hB : ∀ x, inB x = true ↔ x ∈ B) (t : Cand5) :
    Set.ncard {a ∈ E | ∀ x ∈ (candToFinset t : Set V12) ∩ B, ¬ Orthogonal a x} =
      (v12OutlocBoolList F (candModelFun t) inB).length := by
  rw [outloc_eq_list F (candModelFun t) inB hE (fun x ↦ by simp [candToFinset]) hB]
  let L := v12OutlocBoolList F (candModelFun t) inB
  have hset : ({x | x ∈ L} : Set V12) = (L.toFinset : Set V12) := by ext x; simp
  rw [hset, Set.ncard_coe_finset]; exact List.toFinset_card_of_nodup (List.Nodup.filter _ hFnd)

private theorem list_countP_to_finset_card {α : Type*} [DecidableEq α] (l : List α)
    (hl : l.Nodup) (p : α → Bool) :
    (l.toFinset.filter fun a ↦ p a = true).card = l.countP p := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl; rw [List.toFinset_cons, Finset.filter_insert, List.countP_cons]
    have hnt : a ∉ t.toFinset.filter fun x ↦ p x = true := by simp [hl.1]
    by_cases ha : p a = true <;> simp [ha, Finset.card_insert_of_notMem hnt, ih hl.2]

private theorem count_v12Models_of_bool (P : Finset V12 → Prop) (q : Cand5 → Bool)
    (hpq : ∀ t : Cand5, v12PredAll t = true → (P (candToFinset t) ↔ q t = true)) :
    Set.ncard {M | M ∈ v12Models ∧ P M} = allCandTuples.countP fun t ↦ v12PredAll t && q t := by
  classical
  have hnd : v12ModelCands.Nodup := List.Nodup.filter _ allCandTuples_nodup
  have hset : ({M | M ∈ v12Models ∧ P M} : Set (Finset V12)) =
      ((v12Models.filter P : Finset (Finset V12)) : Set (Finset V12)) := by ext M; simp
  rw [hset, Set.ncard_coe_finset, v12Models_eq_image]
  have himg : ((v12ModelCands.toFinset.image candToFinset).filter P) =
      (v12ModelCands.toFinset.filter fun t ↦ q t = true).image candToFinset := by
    ext M; simp only [Finset.mem_filter, Finset.mem_image, List.mem_toFinset, v12ModelCands,
      List.mem_filter]
    exact ⟨fun ⟨⟨t, ⟨ht, hpred⟩, hEq⟩, hPM⟩ ↦
        ⟨t, ⟨⟨ht, hpred⟩, (hpq t hpred).mp (hEq ▸ hPM)⟩, hEq⟩,
      fun ⟨t, ⟨⟨ht, hpred⟩, hqt⟩, hEq⟩ ↦
        ⟨⟨t, ⟨ht, hpred⟩, hEq⟩, hEq ▸ (hpq t hpred).mpr hqt⟩⟩
  rw [himg, Finset.card_image_of_injective _ candModelFun_injective,
    list_countP_to_finset_card _ hnd, v12ModelCands, List.countP_filter]
  congr 1; funext t; exact Bool.and_comm (q t) (v12PredAll t)

private theorem v12Inter_nonempty_iff_cand (t : Cand5) :
    (((candToFinset t : Set V12) ∩ v12E1).Nonempty ∧
      ((candToFinset t : Set V12) ∩ v12E2).Nonempty) ↔
    ((candModelFun t .v5 || candModelFun t .v7 || candModelFun t .v3) &&
      (candModelFun t .v11 || candModelFun t .v7 || candModelFun t .v9)) = true := by
  have hmem x : x ∈ (candToFinset t : Set V12) ↔ candModelFun t x = true := by simp [candToFinset]
  simp only [Set.Nonempty, Set.mem_inter_iff, hmem, v12E1_def, v12E2_def,
    Set.mem_insert_iff, Set.mem_singleton_iff, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨fun ⟨⟨x, htx, hx⟩, ⟨y, hty, hy⟩⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · rcases hx with rfl | rfl | rfl <;> simp [htx]
  · rcases hy with rfl | rfl | rfl <;> simp [hty]
  · rcases h1 with (h | h) | h <;> exact ⟨_, h, by simp⟩
  · rcases h2 with (h | h) | h <;> exact ⟨_, h, by simp⟩

/-- Exact finite counts for models of `𝒯₁₂` (Appendix C, `rem:empty-pointer`, `subsec:dispfree`):
`53` total, `5` dispersion-free, `18` making both `P₀` and `Q₀` sharp, and `11` leaving at least
one of `P₀, Q₀` non-actualizable. -/
theorem v12_model_counts {r₁ r₂ r₃ t₁ t₂ t₃ : ℝ}
    (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃) (hr23 : r₂ ≠ r₃)
    (ht12 : t₁ ≠ t₂) (ht13 : t₁ ≠ t₃) (ht23 : t₂ ≠ t₃) :
    let P₀ := obsP0 r₁ r₂ r₃ hr12 hr13 hr23
    let Q₀ := obsQ0 t₁ t₂ t₃ ht12 ht13 ht23
    v12Models.card = 53 ∧
    Set.ncard {M ∈ v12Models | IsDispersionFree V12 g12 (M : Set V12)} = 5 ∧
    Set.ncard {M ∈ v12Models |
      IsSharp (v12Intrinsic (M : Set V12)) P₀ ∧ IsSharp (v12Intrinsic (M : Set V12)) Q₀} = 18 ∧
    Set.ncard {M ∈ v12Models |
      ¬ IsActualizable (v12Intrinsic (M : Set V12)) P₀ ∨
      ¬ IsActualizable (v12Intrinsic (M : Set V12)) Q₀} = 11 := by
  classical
  intro P₀ Q₀
  have hcnt := v12ModelCands_counts
  have hc1 t : (Outloc g12 (candToFinset t : Set V12) P₀).ncard =
      (v12OutlocBoolList [.v5, .v7, .v3] (candModelFun t) v12InB1).length := by
    rw [outloc_obsP0_eq]
    exact outloc_cand_card (by decide) (fun a ↦ by simp [v12E1_def]) v12InB1
      (fun x ↦ (mem_v12B1_iff x).symm) t
  have hc2 t : (Outloc g12 (candToFinset t : Set V12) Q₀).ncard =
      (v12OutlocBoolList [.v11, .v7, .v9] (candModelFun t) v12InB2).length := by
    rw [outloc_obsQ0_eq]
    exact outloc_cand_card (by decide) (fun a ↦ by simp [v12E2_def]) v12InB2
      (fun x ↦ (mem_v12B2_iff x).symm) t
  have hfin1 M : (Outloc g12 M P₀).Finite := by
    rw [outloc_obsP0_eq]; exact ((by simp [v12E1_def] : v12E1.Finite).subset fun _ h ↦ h.1)
  have hfin2 M : (Outloc g12 M Q₀).Finite := by
    rw [outloc_obsQ0_eq]; exact ((by simp [v12E2_def] : v12E2.Finite).subset fun _ h ↦ h.1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [v12Models_eq_image, Finset.card_image_of_injective _ candModelFun_injective,
      v12ModelCands, List.toFinset_card_of_nodup (List.Nodup.filter _ allCandTuples_nodup),
      ← List.countP_eq_length_filter]
    exact hcnt.1
  · rw [count_v12Models_of_bool _
        (fun t ↦ (candModelFun t .v5 || candModelFun t .v7 || candModelFun t .v3) &&
          (candModelFun t .v11 || candModelFun t .v7 || candModelFun t .v9))
        fun t ht ↦ by
          have hM := isModel_candToFinset_of_pred ht
          have hs1 : ((candToFinset t : Set V12) ∩ v12E1).Subsingleton :=
            isModel_inter_isPreFrame_subsingleton hM ((isPreFrame_v12_iff v12E1).mpr (Or.inl rfl))
          have hs2 : ((candToFinset t : Set V12) ∩ v12E2).Subsingleton :=
            isModel_inter_isPreFrame_subsingleton hM ((isPreFrame_v12_iff v12E2).mpr (Or.inr rfl))
          have hnc1 : ((candToFinset t : Set V12) ∩ v12E1).ncard = 1 ↔
              ((candToFinset t : Set V12) ∩ v12E1).Nonempty := by
            rcases hs1.eq_empty_or_singleton with h | ⟨p, hp⟩
            · simp [h]
            · simp [hp]
          have hnc2 : ((candToFinset t : Set V12) ∩ v12E2).ncard = 1 ↔
              ((candToFinset t : Set V12) ∩ v12E2).Nonempty := by
            rcases hs2.eq_empty_or_singleton with h | ⟨p, hp⟩
            · simp [h]
            · simp [hp]
          rw [isDispersionFree_v12_iff, and_iff_right hM, hnc1, hnc2,
            v12Inter_nonempty_iff_cand]]
    exact (congrArg (allCandTuples.countP ·)
      (funext fun t ↦ by simp [v12PredDisp, Bool.and_assoc])).trans hcnt.2.1
  · rw [count_v12Models_of_bool _ (fun t ↦
        decide ((v12OutlocBoolList [.v5, .v7, .v3] (candModelFun t) v12InB1).length = 1) &&
        decide ((v12OutlocBoolList [.v11, .v7, .v9] (candModelFun t) v12InB2).length = 1))
        fun t ht ↦ by
          have hM := isModel_candToFinset_of_pred ht
          rw [isSharp_v12Intrinsic_iff hM P₀, isSharp_v12Intrinsic_iff hM Q₀, hc1 t, hc2 t,
            Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]]
    exact (congrArg (allCandTuples.countP ·)
      (funext fun t ↦ by simp [v12PredSharp, Bool.and_assoc])).trans hcnt.2.2.1
  · rw [count_v12Models_of_bool _ (fun t ↦
        decide ((v12OutlocBoolList [.v5, .v7, .v3] (candModelFun t) v12InB1).length = 0) ||
        decide ((v12OutlocBoolList [.v11, .v7, .v9] (candModelFun t) v12InB2).length = 0))
        fun t ht ↦ by
          have hM := isModel_candToFinset_of_pred ht
          rw [isActualizable_v12Intrinsic_iff hM P₀, isActualizable_v12Intrinsic_iff hM Q₀,
            ← Set.ncard_pos (hfin1 _), ← Set.ncard_pos (hfin2 _), not_lt, not_lt,
            Nat.le_zero, Nat.le_zero, hc1 t, hc2 t, Bool.or_eq_true, decide_eq_true_eq,
            decide_eq_true_eq]]
    exact (congrArg (allCandTuples.countP ·)
      (funext fun t ↦ by simp [v12PredEmpty])).trans hcnt.2.2.2

/-- Simple uncertainty example (`subsec:simpleunc`): in `M₅ = {5}* = {5, 2, 6, 1}`, `P₀` is
sharp with pointer `{r₁}` (uncertainty `0`, `Outloc = {5}`), while `Q₀` has pointer `{t₁, t₃}`
(uncertainty `1`, `Outloc = {9, 11}`). -/
theorem v12_simple_uncertainty {r₁ r₂ r₃ t₁ t₂ t₃ : ℝ}
    (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃) (hr23 : r₂ ≠ r₃)
    (ht12 : t₁ ≠ t₂) (ht13 : t₁ ≠ t₃) (ht23 : t₂ ≠ t₃) :
    let P₀ := obsP0 r₁ r₂ r₃ hr12 hr13 hr23
    let Q₀ := obsQ0 t₁ t₂ t₃ ht12 ht13 ht23
    let M₅ : Set V12 := pureCertaintyModel g12 .v5
    M₅ = {.v5, .v2, .v6, .v1} ∧
      IsModel M₅ T12 ∧
      modelPointerSet g12 M₅ P₀ = {r₁} ∧
      IsSharp (v12Intrinsic M₅) P₀ ∧
      uncertainty (v12Intrinsic M₅) P₀ = 0 ∧
      Outloc g12 M₅ P₀ = {.v5} ∧
      modelPointerSet g12 M₅ Q₀ = {t₁, t₃} ∧
      ¬ IsSharp (v12Intrinsic M₅) Q₀ ∧
      uncertainty (v12Intrinsic M₅) Q₀ = 1 ∧
      Outloc g12 M₅ Q₀ = {.v9, .v11} := by
  intro P₀ Q₀
  have hM5eq : pureCertaintyModel g12 V12.v5 = ({.v5, .v2, .v6, .v1} : Set V12) := by
    rw [pureCertaintyModel_def, v12_clusterStar_v5]
  have hM5mod : IsModel ({.v5, .v2, .v6, .v1} : Set V12) T12 := by
    rw [← v12_clusterStar_v5]
    exact (isCluster_singleton_of_ne_bot (by decide : V12.v5 ≠ ⊥) (g := g12)).isModel_clusterStar
  have ho1 : Outloc g12 ({.v5, .v2, .v6, .v1} : Set V12) P₀ = {.v5} := by
    rw [outloc_obsP0_of_list [.v5, .v2, .v6, .v1] [.v5] (fun _ ↦ by simp) (by decide)
      hr12 hr13 hr23]
    ext x; simp
  have ho2 : Outloc g12 ({.v5, .v2, .v6, .v1} : Set V12) Q₀ = {.v9, .v11} := by
    rw [outloc_obsQ0_of_list [.v5, .v2, .v6, .v1] [.v11, .v9] (fun _ ↦ by simp) (by decide)
      ht12 ht13 ht23]
    ext x; simp [or_comm]
  have hP : modelPointerSet g12 ({.v5, .v2, .v6, .v1} : Set V12) P₀ = {r₁} := by
    rw [modelPointerSet_obsP0_of_outloc hM5mod hr12 hr13 hr23 ho1]; ext x; simp
  have hQ : modelPointerSet g12 ({.v5, .v2, .v6, .v1} : Set V12) Q₀ = {t₁, t₃} := by
    rw [modelPointerSet_obsQ0_of_outloc hM5mod ht12 ht13 ht23 ho2]; ext x; simp [or_comm]
  have hnc2 : ({.v9, .v11} : Set V12).ncard = 2 := Set.ncard_pair (by decide)
  dsimp only; rw [hM5eq]
  refine ⟨rfl, hM5mod, hP, ?_, ?_, ho1, hQ, ?_, ?_, ho2⟩
  · rw [isSharp_v12Intrinsic_iff hM5mod, ho1, Set.ncard_singleton]
  · rw [uncertainty_v12Intrinsic_eq hM5mod, ho1, Set.ncard_singleton]
  · rw [isSharp_v12Intrinsic_iff hM5mod, ho2, hnc2]; decide
  · rw [uncertainty_v12Intrinsic_eq hM5mod, ho2, hnc2]

/-! ### 3. Measurement Back-Action and Hidden Variables (§§14–15) -/

/-- Theorem `thm:backaction` and the §14 worked transition: for `Q₀`-outcomes `a ∈ {7, 9, 11}`,
the post-measurement model `measUpdate g12 a` keeps `P₀` sharp at `7` and gives `P₀` pointer
`{r₁, r₃}` (uncertainty `1`) at `9` and `11`, while `M₅ ↦ {9}*` realizes `9 ∈ Outglob g12 M₅ Q₀`
and turns sharp `P₀` into uncertain `P₀`. -/
theorem v12_backaction {r₁ r₂ r₃ t₁ t₂ t₃ : ℝ}
    (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃) (hr23 : r₂ ≠ r₃)
    (ht12 : t₁ ≠ t₂) (ht13 : t₁ ≠ t₃) (ht23 : t₂ ≠ t₃) :
    let P₀ := obsP0 r₁ r₂ r₃ hr12 hr13 hr23
    let Q₀ := obsQ0 t₁ t₂ t₃ ht12 ht13 ht23
    let M₅ : Set V12 := pureCertaintyModel g12 .v5
    let M' : Set V12 := measUpdate g12 .v9
    (Outloc g12 (measUpdate g12 .v7) P₀ = {.v7} ∧
      modelPointerSet g12 (measUpdate g12 .v7) P₀ = {r₂} ∧
      IsSharp (v12Intrinsic (measUpdate g12 .v7)) P₀ ∧
      uncertainty (v12Intrinsic (measUpdate g12 .v7)) P₀ = 0) ∧
    (Outloc g12 (measUpdate g12 .v9) P₀ = {.v3, .v5} ∧
      modelPointerSet g12 (measUpdate g12 .v9) P₀ = {r₁, r₃} ∧
      ¬ IsSharp (v12Intrinsic (measUpdate g12 .v9)) P₀ ∧
      uncertainty (v12Intrinsic (measUpdate g12 .v9)) P₀ = 1) ∧
    (Outloc g12 (measUpdate g12 .v11) P₀ = {.v3, .v5} ∧
      modelPointerSet g12 (measUpdate g12 .v11) P₀ = {r₁, r₃} ∧
      ¬ IsSharp (v12Intrinsic (measUpdate g12 .v11)) P₀ ∧
      uncertainty (v12Intrinsic (measUpdate g12 .v11)) P₀ = 1) ∧
    (Outglob g12 M₅ Q₀ = {.v9, .v11} ∧
      M' = {.v9, .v10, .v6, .v1} ∧
      IsSharp (v12Intrinsic M') Q₀ ∧
      modelPointerSet g12 M' Q₀ = {t₃} ∧
      Outloc g12 M' P₀ = {.v3, .v5} ∧
      uncertainty (v12Intrinsic M') P₀ = 1) := by
  intro P₀ Q₀ M₅ M'
  have h7star := v12_clusterStar_eq_of_list (C := {.v7}) (M := {.v7, .v2, .v4, .v8, .v10, .v1})
    [.v7] [.v7, .v2, .v4, .v8, .v10, .v1] (fun _ ↦ by simp) (fun _ ↦ by simp) (by decide)
  have h9star := v12_clusterStar_eq_of_list (C := {.v9}) (M := {.v9, .v10, .v6, .v1})
    [.v9] [.v9, .v10, .v6, .v1] (fun _ ↦ by simp) (fun _ ↦ by simp) (by decide)
  have h11star := v12_clusterStar_eq_of_list (C := {.v11}) (M := {.v11, .v8, .v6, .v1})
    [.v11] [.v11, .v8, .v6, .v1] (fun _ ↦ by simp) (fun _ ↦ by simp) (by decide)
  have h7eq : measUpdate g12 .v7 = ({.v7, .v2, .v4, .v8, .v10, .v1} : Set V12) := by
    rw [measUpdate_def, pureCertaintyModel_def, h7star]
  have h9eq : measUpdate g12 .v9 = ({.v9, .v10, .v6, .v1} : Set V12) := by
    rw [measUpdate_def, pureCertaintyModel_def, h9star]
  have h11eq : measUpdate g12 .v11 = ({.v11, .v8, .v6, .v1} : Set V12) := by
    rw [measUpdate_def, pureCertaintyModel_def, h11star]
  have hM7 : IsModel (measUpdate g12 .v7) T12 :=
    isModel_measUpdate Q₀ (by rw [obsQ0_frame]; simp [v12E2_def])
  have hM9 : IsModel (measUpdate g12 .v9) T12 :=
    isModel_measUpdate Q₀ (by rw [obsQ0_frame]; simp [v12E2_def])
  have hM11 : IsModel (measUpdate g12 .v11) T12 :=
    isModel_measUpdate Q₀ (by rw [obsQ0_frame]; simp [v12E2_def])
  have ho7 : Outloc g12 (measUpdate g12 .v7) P₀ = {.v7} := by
    rw [h7eq, outloc_obsP0_of_list [.v7, .v2, .v4, .v8, .v10, .v1] [.v7]
      (fun _ ↦ by simp) (by decide) hr12 hr13 hr23]
    ext x; simp
  have ho9 : Outloc g12 (measUpdate g12 .v9) P₀ = {.v3, .v5} := by
    rw [h9eq, outloc_obsP0_of_list [.v9, .v10, .v6, .v1] [.v5, .v3]
      (fun _ ↦ by simp) (by decide) hr12 hr13 hr23]
    ext x; simp [or_comm]
  have ho11 : Outloc g12 (measUpdate g12 .v11) P₀ = {.v3, .v5} := by
    rw [h11eq, outloc_obsP0_of_list [.v11, .v8, .v6, .v1] [.v5, .v3]
      (fun _ ↦ by simp) (by decide) hr12 hr13 hr23]
    ext x; simp [or_comm]
  have ho9Q : Outloc g12 (measUpdate g12 .v9) Q₀ = {.v9} := by
    rw [h9eq, outloc_obsQ0_of_list [.v9, .v10, .v6, .v1] [.v9]
      (fun _ ↦ by simp) (by decide) ht12 ht13 ht23]
    ext x; simp
  have hM5eq : M₅ = ({.v5, .v2, .v6, .v1} : Set V12) := by
    dsimp only [M₅]; rw [pureCertaintyModel_def, v12_clusterStar_v5]
  have hog5Q : Outglob g12 M₅ Q₀ = {.v9, .v11} := by
    rw [hM5eq, outglob_eq_list [.v11, .v7, .v9] ([.v5, .v2, .v6, .v1] : List V12).contains
      (fun a ↦ by rw [obsQ0_frame]; simp [v12E2_def]) (fun x ↦ by simp)]
    rw [show v12OutglobBoolList [.v11, .v7, .v9] ([.v5, .v2, .v6, .v1] : List V12).contains =
      [.v11, .v9] from by decide]
    ext x; simp [or_comm]
  have hnc35 : ({.v3, .v5} : Set V12).ncard = 2 := Set.ncard_pair (by decide)
  refine ⟨⟨ho7, ?_, ?_, ?_⟩, ⟨ho9, ?_, ?_, ?_⟩, ⟨ho11, ?_, ?_, ?_⟩,
      hog5Q, h9eq, ?_, ?_, ho9, ?_⟩
  · rw [modelPointerSet_obsP0_of_outloc hM7 hr12 hr13 hr23 ho7]; ext x; simp
  · rw [isSharp_v12Intrinsic_iff hM7, ho7, Set.ncard_singleton]
  · rw [uncertainty_v12Intrinsic_eq hM7, ho7, Set.ncard_singleton]
  · rw [modelPointerSet_obsP0_of_outloc hM9 hr12 hr13 hr23 ho9]; ext x; simp [or_comm]
  · rw [isSharp_v12Intrinsic_iff hM9, ho9, hnc35]; decide
  · rw [uncertainty_v12Intrinsic_eq hM9, ho9, hnc35]
  · rw [modelPointerSet_obsP0_of_outloc hM11 hr12 hr13 hr23 ho11]; ext x; simp [or_comm]
  · rw [isSharp_v12Intrinsic_iff hM11, ho11, hnc35]; decide
  · rw [uncertainty_v12Intrinsic_eq hM11, ho11, hnc35]
  · rw [isSharp_v12Intrinsic_iff hM9, ho9Q, Set.ncard_singleton]
  · rw [modelPointerSet_obsQ0_of_outloc hM9 ht12 ht13 ht23 ho9Q]; ext x; simp
  · rw [uncertainty_v12Intrinsic_eq hM9, ho9, hnc35]

/-- Boolean characteristic table for the five two-valued homomorphisms on `V12` (§15). -/
@[expose] def v12KSHomBool : Fin 5 → V12 → Bool
  | 0 => fun x ↦ v12LeBool .v7 x
  | 1 => fun x ↦ v12LeBool .v5 x || v12LeBool .v11 x
  | 2 => fun x ↦ v12LeBool .v5 x || v12LeBool .v9 x
  | 3 => fun x ↦ v12LeBool .v3 x || v12LeBool .v11 x
  | 4 => fun x ↦ v12LeBool .v3 x || v12LeBool .v9 x

private theorem v12KSHomBool_props_bool :
    ((List.finRange 5).all fun k ↦
      v12KSHomBool k .v1 && !(v12KSHomBool k .v0) &&
      (allV12List.all fun x ↦ v12KSHomBool k (v12Compl x) == !(v12KSHomBool k x)) &&
      ((List.finRange 8).all fun j ↦ allV12List.all fun x ↦ allV12List.all fun y ↦
        !(v12CompMemBool j x && v12CompMemBool j y) ||
        (v12KSHomBool k (v12Sup x y) == (v12KSHomBool k x || v12KSHomBool k y) &&
         v12KSHomBool k (v12Inf x y) == (v12KSHomBool k x && v12KSHomBool k y)))) &&
    (allV12List.all fun x ↦ allV12List.all fun y ↦
      decide (x = y) || ((List.finRange 5).any fun k ↦
        v12KSHomBool k x != v12KSHomBool k y)) &&
    (allV12List.all fun x ↦ allV12List.all fun y ↦
      v12LeBool x y == ((List.finRange 5).all fun k ↦
        !(v12KSHomBool k x) || v12KSHomBool k y)) = true := by decide

private theorem v12KSHomBool_props :
    (∀ k : Fin 5, v12KSHomBool k .v1 = true ∧ v12KSHomBool k .v0 = false ∧
      (∀ x, v12KSHomBool k (v12Compl x) = !(v12KSHomBool k x)) ∧
      (∀ j : Fin 8, ∀ x y, v12CompMemBool j x = true → v12CompMemBool j y = true →
        v12KSHomBool k (v12Sup x y) = (v12KSHomBool k x || v12KSHomBool k y) ∧
        v12KSHomBool k (v12Inf x y) = (v12KSHomBool k x && v12KSHomBool k y))) ∧
    (∀ x y : V12, x ≠ y → ∃ k : Fin 5, v12KSHomBool k x ≠ v12KSHomBool k y) ∧
    (∀ x y : V12, v12LeBool x y = true ↔
      ∀ k : Fin 5, v12KSHomBool k x = true → v12KSHomBool k y = true) := by
  have hb := v12KSHomBool_props_bool
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, decide_eq_true_eq, List.any_eq_true, bne_iff_ne] at hb
  refine ⟨fun k ↦ ?_, fun x y hne ↦ ?_, fun x y ↦ ?_⟩
  · have hk := hb.1.1 k (List.mem_finRange k)
    refine ⟨hk.1.1.1, hk.1.1.2, fun x ↦ hk.1.2 x (mem_allV12List x), fun j x y hx hy ↦ ?_⟩
    have hj :=
      (hk.2 j (List.mem_finRange j) x (mem_allV12List x) y (mem_allV12List y)).resolve_left
        (by simp [hx, hy])
    exact ⟨hj.1, hj.2⟩
  · obtain ⟨k, _, hk⟩ := (hb.1.2 x (mem_allV12List x) y (mem_allV12List y)).resolve_left hne
    exact ⟨k, hk⟩
  · rw [hb.2 x (mem_allV12List x) y (mem_allV12List y), List.all_eq_true]
    simp only [Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨fun h k hk ↦ (h k (List.mem_finRange k)).resolve_left (by simp [hk]), fun h k _ ↦ ?_⟩
    by_cases hkx : v12KSHomBool k x = true
    · exact Or.inr (h k hkx)
    · exact Or.inl (Bool.eq_false_iff.mpr hkx)

/-- Extension of the `k`-th KS-function (`{7}`, `{5,11}`, `{5,9}`, `{3,11}`, `{3,9}`) to a
`TwoValuedHom V12` (§15 `sec:hv`). -/
noncomputable def v12TwoValuedHom (k : Fin 5) : TwoValuedHom V12 :=
  TwoValuedHom.ofComponentHom (v12KSHomBool k) fun B hB ↦ by
    obtain ⟨j, rfl⟩ := (mem_v12Components_iff_exists_tag B).mp hB
    have hk := v12KSHomBool_props.1 k; let _ := boolAlg (v12CompSet j) hB
    exact ⟨{ toFun := fun x ↦ v12KSHomBool k x.1
             map_sup' := fun x y ↦
               (hk.2.2.2 j x.1 y.1 ((mem_v12CompSet_iff j x.1).mp x.2)
                 ((mem_v12CompSet_iff j y.1).mp y.2)).1
             map_inf' := fun x y ↦
               (hk.2.2.2 j x.1 y.1 ((mem_v12CompSet_iff j x.1).mp x.2)
                 ((mem_v12CompSet_iff j y.1).mp y.2)).2
             map_top' := by change v12KSHomBool k ((⊤ : v12CompSet j) : V12) = true
                            rw [coe_top hB]; exact hk.1
             map_bot' := by change v12KSHomBool k ((⊥ : v12CompSet j) : V12) = false
                            rw [coe_bot hB]; exact hk.2.1 }, fun _ ↦ rfl⟩

/-- Pointwise evaluation of `v12TwoValuedHom k`. -/
@[simp, grind =]
theorem v12TwoValuedHom_apply (k : Fin 5) (x : V12) :
    v12TwoValuedHom k x = v12KSHomBool k x := by
  dsimp only [v12TwoValuedHom]; exact TwoValuedHom.ofComponentHom_apply _ _ x

/-- The five two-valued homomorphisms on `V12` extending the five KS-functions (`sec:hv`). -/
noncomputable def fiveV12Homs : List (TwoValuedHom V12) := (List.finRange 5).map v12TwoValuedHom

private def ksA1 : Fin 5 → V12 | 0 => .v7 | 1 | 2 => .v5 | 3 | 4 => .v3
private def ksA2 : Fin 5 → V12 | 0 => .v7 | 1 | 3 => .v11 | 2 | 4 => .v9

private theorem ks_atoms_bool :
    ((List.finRange 5).all fun k ↦
      v12InE1 (ksA1 k) && v12KSHomBool k (ksA1 k) &&
      (allV12List.all fun y ↦
        !(v12InE1 y && v12KSHomBool k y) || decide (y = ksA1 k)) &&
      v12InE2 (ksA2 k) && v12KSHomBool k (ksA2 k) &&
      (allV12List.all fun y ↦
        !(v12InE2 y && v12KSHomBool k y) || decide (y = ksA2 k))) &&
    (allV12List.all fun a1 ↦ allV12List.all fun a2 ↦
      !(v12InE1 a1 && v12InE2 a2 && (decide (a1 = .v7) == decide (a2 = .v7))) ||
      (List.finRange 5).any fun k ↦
        decide (ksA1 k = a1) && decide (ksA2 k = a2)) &&
    ((List.finRange 5).all fun k1 ↦ (List.finRange 5).all fun k2 ↦
      !(decide (ksA1 k1 = ksA1 k2) && decide (ksA2 k1 = ksA2 k2)) ||
        decide (k1 = k2)) = true := by decide

private theorem ks_atoms_decide :
    (∀ k : Fin 5,
      v12InE1 (ksA1 k) = true ∧ v12KSHomBool k (ksA1 k) = true ∧
      (∀ y : V12, v12InE1 y = true → v12KSHomBool k y = true → y = ksA1 k) ∧
      v12InE2 (ksA2 k) = true ∧ v12KSHomBool k (ksA2 k) = true ∧
      (∀ y : V12, v12InE2 y = true → v12KSHomBool k y = true → y = ksA2 k)) ∧
    (∀ a1 a2 : V12, v12InE1 a1 = true → v12InE2 a2 = true →
      (a1 = .v7 ↔ a2 = .v7) → ∃! k : Fin 5, ksA1 k = a1 ∧ ksA2 k = a2) := by
  have hb := ks_atoms_bool
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, List.any_eq_true] at hb
  refine ⟨fun k ↦ ?_, fun a1 a2 ha1 ha2 heqv ↦ ?_⟩
  · have hk := hb.1.1 k (List.mem_finRange k)
    refine ⟨hk.1.1.1.1.1, hk.1.1.1.1.2, fun y hy1 hy2 ↦
        (hk.1.1.1.2 y (mem_allV12List y)).resolve_left (by simp [hy1, hy2]),
      hk.1.1.2, hk.1.2, fun y hy1 hy2 ↦
        (hk.2 y (mem_allV12List y)).resolve_left (by simp [hy1, hy2])⟩
  · have hnot : (v12InE1 a1 && v12InE2 a2 &&
        (decide (a1 = .v7) == decide (a2 = .v7))) = true := by
      simp [ha1, ha2, heqv]
    obtain ⟨k, _, hk1, hk2⟩ :=
      (hb.1.2 a1 (mem_allV12List a1) a2 (mem_allV12List a2)).resolve_left (by simp [hnot])
    exact ⟨k, ⟨hk1, hk2⟩, fun k' hk' ↦
      (hb.2 k' (List.mem_finRange k') k (List.mem_finRange k)).resolve_left
        (by simp [hk'.1, hk'.2, hk1, hk2])⟩

private theorem isAtom_ksA1 (k : Fin 5) : IsAtom (ksA1 k) :=
  (v12_isAtom_iff _).mpr (by fin_cases k <;> simp [ksA1])
private theorem isAtom_ksA2 (k : Fin 5) : IsAtom (ksA2 k) :=
  (v12_isAtom_iff _).mpr (by fin_cases k <;> simp [ksA2])

/-- Every member of `fiveV12Homs` restricts to a canonical `IsKSFunction V12`, `fiveV12Homs`
enumerates all five KS-functions uniquely, and `fiveV12Homs` separates points of `V12` (`sec:hv`).
-/
theorem fiveV12Homs_properties :
    fiveV12Homs.length = 5 ∧
    (∀ k : Fin 5, IsKSFunction V12 (fun a : {a : V12 // IsAtom a} ↦ v12TwoValuedHom k a.1)) ∧
    (∀ f : {a : V12 // IsAtom a} → Bool, IsKSFunction V12 f →
      ∃! k : Fin 5, ∀ a : {a : V12 // IsAtom a}, f a = v12TwoValuedHom k a.1) ∧
    (∀ x y : V12, x ≠ y → ∃ f ∈ fiveV12Homs, f x ≠ f y) := by
  refine ⟨by simp [fiveV12Homs], fun k ↦ isKSFunction_iff.mpr fun E hE ↦ ?_,
    fun f hf ↦ ?_, fun x y hxy ↦ ?_⟩
  · have hk := ks_atoms_decide.1 k
    rcases (v12_isFrame_iff E).mp hE with rfl | rfl
    · refine ⟨⟨ksA1 k, isAtom_ksA1 k⟩, ⟨(mem_v12E1_iff _).mpr hk.1, by simp [hk.2.1]⟩,
        fun y ⟨hyE, hy⟩ ↦ Subtype.ext
          (hk.2.2.1 y.1 ((mem_v12E1_iff y.1).mp hyE) (by simpa using hy))⟩
    · refine ⟨⟨ksA2 k, isAtom_ksA2 k⟩, ⟨(mem_v12E2_iff _).mpr hk.2.2.2.1, by simp [hk.2.2.2.2.1]⟩,
        fun y ⟨hyE, hy⟩ ↦ Subtype.ext
          (hk.2.2.2.2.2 y.1 ((mem_v12E2_iff y.1).mp hyE) (by simpa using hy))⟩
  · obtain ⟨a1, ⟨ha1E, ha1f⟩, ha1u⟩ :=
      (isKSFunction_iff.mp hf) v12E1 ((v12_isFrame_iff v12E1).mpr (Or.inl rfl))
    obtain ⟨a2, ⟨ha2E, ha2f⟩, ha2u⟩ :=
      (isKSFunction_iff.mp hf) v12E2 ((v12_isFrame_iff v12E2).mpr (Or.inr rfl))
    have h7at : IsAtom V12.v7 := (v12_isAtom_iff .v7).mpr (by simp)
    obtain ⟨k, ⟨hk1, hk2⟩, hkuniq⟩ := ks_atoms_decide.2 a1.1 a2.1 ((mem_v12E1_iff a1.1).mp ha1E)
      ((mem_v12E2_iff a2.1).mp ha2E)
      ⟨fun h ↦ (congrArg Subtype.val
          (ha2u ⟨.v7, h7at⟩ ⟨by simp [v12E2_def], by
            have ha1eq : a1 = ⟨.v7, h7at⟩ := Subtype.ext h
            rwa [← ha1eq]⟩)).symm,
       fun h ↦ (congrArg Subtype.val
          (ha1u ⟨.v7, h7at⟩ ⟨by simp [v12E1_def], by
            have ha2eq : a2 = ⟨.v7, h7at⟩ := Subtype.ext h
            rwa [← ha2eq]⟩)).symm⟩
    refine ⟨k, fun a ↦ ?_, fun k' hk' ↦ hkuniq k' ?_⟩
    · simp only [v12TwoValuedHom_apply]; have hk := ks_atoms_decide.1 k
      have hE1 (z : {x : V12 // IsAtom x}) (hzE : z.1 ∈ v12E1) :
          f z = true ↔ v12KSHomBool k z.1 = true :=
        ⟨fun hz ↦ by
            have heq : z = a1 := ha1u z ⟨hzE, hz⟩
            rw [heq, ← hk1]; exact hk.2.1,
         fun hz ↦ by
            have heq : z.1 = a1.1 := (hk.2.2.1 z.1 ((mem_v12E1_iff z.1).mp hzE) hz).trans hk1
            have heq' : z = a1 := Subtype.ext heq
            rw [heq']; exact ha1f⟩
      have hE2 (z : {x : V12 // IsAtom x}) (hzE : z.1 ∈ v12E2) :
          f z = true ↔ v12KSHomBool k z.1 = true :=
        ⟨fun hz ↦ by
            have heq : z = a2 := ha2u z ⟨hzE, hz⟩
            rw [heq, ← hk2]; exact hk.2.2.2.2.1,
         fun hz ↦ by
            have heq : z.1 = a2.1 :=
              (hk.2.2.2.2.2 z.1 ((mem_v12E2_iff z.1).mp hzE) hz).trans hk2
            have heq' : z = a2 := Subtype.ext heq
            rw [heq']; exact ha2f⟩
      rcases a with ⟨a, ha⟩
      rcases (v12_isAtom_iff a).mp ha with rfl | rfl | rfl | rfl | rfl
      iterate 3 exact Bool.eq_iff_iff.mpr (hE1 _ (by simp [v12E1_def]))
      all_goals exact Bool.eq_iff_iff.mpr (hE2 _ (by simp [v12E2_def]))
    · have hk'a := ks_atoms_decide.1 k'
      have ha1eq : ⟨ksA1 k', isAtom_ksA1 k'⟩ = a1 := ha1u ⟨ksA1 k', isAtom_ksA1 k'⟩
        ⟨(mem_v12E1_iff _).mpr hk'a.1,
          by rw [hk' ⟨ksA1 k', isAtom_ksA1 k'⟩, v12TwoValuedHom_apply]; exact hk'a.2.1⟩
      have ha2eq : ⟨ksA2 k', isAtom_ksA2 k'⟩ = a2 := ha2u ⟨ksA2 k', isAtom_ksA2 k'⟩
        ⟨(mem_v12E2_iff _).mpr hk'a.2.2.2.1,
          by rw [hk' ⟨ksA2 k', isAtom_ksA2 k'⟩, v12TwoValuedHom_apply]; exact hk'a.2.2.2.2.1⟩
      exact ⟨congrArg Subtype.val ha1eq, congrArg Subtype.val ha2eq⟩
  · obtain ⟨k, hk⟩ := v12KSHomBool_props.2.1 x y hxy
    exact ⟨v12TwoValuedHom k, List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩,
      by simpa [v12TwoValuedHom_apply] using hk⟩

/-- Section 15 dispersion-free witness `M₇ = {7}* = {7, 2, 4, 8, 10, 1}` corresponding to the
two-valued homomorphism selecting the shared atom `7`, making both `P₀` and `Q₀` sharp. -/
theorem v12_m7_dispersionFree {r₁ r₂ r₃ t₁ t₂ t₃ : ℝ}
    (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃) (hr23 : r₂ ≠ r₃)
    (ht12 : t₁ ≠ t₂) (ht13 : t₁ ≠ t₃) (ht23 : t₂ ≠ t₃) :
    let P₀ := obsP0 r₁ r₂ r₃ hr12 hr13 hr23
    let Q₀ := obsQ0 t₁ t₂ t₃ ht12 ht13 ht23
    let M₇ : Set V12 := pureCertaintyModel g12 .v7
    M₇ = {.v7, .v2, .v4, .v8, .v10, .v1} ∧
      IsDispersionFree V12 g12 M₇ ∧
      IsSharp (v12Intrinsic M₇) P₀ ∧
      IsSharp (v12Intrinsic M₇) Q₀ ∧
      modelPointerSet g12 M₇ P₀ = {r₂} ∧
      modelPointerSet g12 M₇ Q₀ = {t₂} := by
  intro P₀ Q₀
  have hM7eq : pureCertaintyModel g12 V12.v7 = ({.v7, .v2, .v4, .v8, .v10, .v1} : Set V12) := by
    rw [pureCertaintyModel_def]
    exact v12_clusterStar_eq_of_list [.v7] [.v7, .v2, .v4, .v8, .v10, .v1]
      (fun _ ↦ by simp) (fun _ ↦ by simp) (by decide)
  have hM7mod : IsModel ({.v7, .v2, .v4, .v8, .v10, .v1} : Set V12) T12 := by
    rw [← hM7eq]
    exact isModel_pureCertaintyModel (isPrimitive_iff.mpr ((v12_isAtom_iff .v7).mpr (by simp)))
  have hE1 : ({.v7, .v2, .v4, .v8, .v10, .v1} : Set V12) ∩ v12E1 = {.v7} := by
    ext x; cases x <;> simp [v12E1_def]
  have hE2 : ({.v7, .v2, .v4, .v8, .v10, .v1} : Set V12) ∩ v12E2 = {.v7} := by
    ext x; cases x <;> simp [v12E2_def]
  have hdf : IsDispersionFree V12 g12 ({.v7, .v2, .v4, .v8, .v10, .v1} : Set V12) :=
    (isDispersionFree_v12_iff _).mpr
      ⟨hM7mod, by rw [hE1, Set.ncard_singleton], by rw [hE2, Set.ncard_singleton]⟩
  have hoP : Outloc g12 ({.v7, .v2, .v4, .v8, .v10, .v1} : Set V12) P₀ = {.v7} := by
    rw [outloc_obsP0_of_list [.v7, .v2, .v4, .v8, .v10, .v1] [.v7]
      (fun _ ↦ by simp) (by decide) hr12 hr13 hr23]
    ext x; simp
  have hoQ : Outloc g12 ({.v7, .v2, .v4, .v8, .v10, .v1} : Set V12) Q₀ = {.v7} := by
    rw [outloc_obsQ0_of_list [.v7, .v2, .v4, .v8, .v10, .v1] [.v7]
      (fun _ ↦ by simp) (by decide) ht12 ht13 ht23]
    ext x; simp
  dsimp only; rw [hM7eq]
  refine ⟨rfl, hdf, ?_, ?_, ?_, ?_⟩
  · rw [isSharp_v12Intrinsic_iff hM7mod, hoP, Set.ncard_singleton]
  · rw [isSharp_v12Intrinsic_iff hM7mod, hoQ, Set.ncard_singleton]
  · rw [modelPointerSet_obsP0_of_outloc hM7mod hr12 hr13 hr23 hoP]; ext x; simp
  · rw [modelPointerSet_obsQ0_of_outloc hM7mod ht12 ht13 ht23 hoQ]; ext x; simp

/-- Explicit Boolean embedding `V12 → Set (Fin 5)` induced by the five two-valued homomorphisms
(`sec:hv`, Kochen–Specker embedding into subsets of hidden states). -/
noncomputable def v12BoolEmbed (x : V12) : Set (Fin 5) :=
  {k | v12TwoValuedHom k x = true}

/-- Definitional expansion of `v12BoolEmbed`. -/
theorem v12BoolEmbed_def (x : V12) : v12BoolEmbed x = {k | v12TwoValuedHom k x = true} := by rfl

/-- Membership characterization of `v12BoolEmbed`. -/
@[simp, grind =]
theorem mem_v12BoolEmbed_iff {x : V12} {k : Fin 5} :
    k ∈ v12BoolEmbed x ↔ v12TwoValuedHom k x = true := Iff.rfl

/-- `v12BoolEmbed : V12 → Set (Fin 5)` is an injective partial Boolean algebra embedding and a
global order embedding (`x ≤ y ↔ v12BoolEmbed x ⊆ v12BoolEmbed y`), preserving `⊥`, `⊤`, `ᶜ`, and
all compatible joins and meets (`sec:hv`). -/
theorem v12BoolEmbed_embedding :
    Function.Injective v12BoolEmbed ∧
    v12BoolEmbed ⊥ = ∅ ∧
    v12BoolEmbed ⊤ = Set.univ ∧
    (∀ x : V12, v12BoolEmbed xᶜ = (v12BoolEmbed x)ᶜ) ∧
    (∀ x y : V12, Compatible x y →
      v12BoolEmbed (x ⊔ y) = v12BoolEmbed x ∪ v12BoolEmbed y ∧
      v12BoolEmbed (x ⊓ y) = v12BoolEmbed x ∩ v12BoolEmbed y) ∧
    (∀ x y : V12, x ≤ y ↔ v12BoolEmbed x ⊆ v12BoolEmbed y) := by
  have hord : ∀ x y : V12, x ≤ y ↔ v12BoolEmbed x ⊆ v12BoolEmbed y := fun x y ↦ by
    simp only [v12_le_iff, Set.subset_def, mem_v12BoolEmbed_iff, v12TwoValuedHom_apply]
    exact v12KSHomBool_props.2.2 x y
  refine ⟨fun x y hxy ↦ le_antisymm ((hord x y).mpr (by rw [hxy])) ((hord y x).mpr (by rw [hxy])),
    ?_, ?_, ?_, fun x y hcomp ↦ ⟨?_, ?_⟩, hord⟩
  · ext k
    simp only [mem_v12BoolEmbed_iff, TwoValuedHom.map_bot, Set.mem_empty_iff_false,
      Bool.false_eq_true]
  · ext k; simp only [mem_v12BoolEmbed_iff, TwoValuedHom.map_top, Set.mem_univ]
  · intro x; ext k
    simp only [Set.mem_compl_iff, mem_v12BoolEmbed_iff, TwoValuedHom.map_compl,
      Bool.not_eq_true', Bool.eq_false_iff]
  · ext k
    rw [← v12_compatible_sup_eq hcomp]
    simp only [Set.mem_union, mem_v12BoolEmbed_iff, TwoValuedHom.map_sup, Bool.or_eq_true]
  · ext k
    rw [← v12_compatible_inf_eq hcomp]
    simp only [Set.mem_inter_iff, mem_v12BoolEmbed_iff, TwoValuedHom.map_inf, Bool.and_eq_true]

end Papers.arxiv_2608_09262
