module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim T. Waddington, Alexander V.
   Gheorghiu, David J. Pym, "Inferentialist Game Semantics (Extended Abstract)",
   arXiv:2607.13855, https://arxiv.org/abs/2607.13855. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13855.Adequacy
public import Papers.arxiv_2607_13855.SandqvistCompleteness

/-!
# Logical Metatheory: Game-Extension Semantics, Simulation Arena, Soundness, and Completeness

Formalization of Game-extension Semantics (G-eS) via support in an arena (Definition 18 & Figure 2),
its equivalence with Sandqvist's base-extension semantics (Corollary 19), direct soundness of
natural deduction `NJ` (Theorem 21), the simulation arena `ℕ` (Definition 22) and its exact
translation duality with Sandqvist's simulation base `𝒩`, properties `(†*)` and `(‡*)`, direct
completeness of `NJ` for G-eS (Theorem 23), and the soundness-and-completeness biconditional
(Corollary 20), following Section 6 and Appendix C of Waddington, Gheorghiu, and Pym
(*Inferentialist Game Semantics*, `arXiv:2607.13855v2`).

All results are proved under standard Lean axioms over a universe-polymorphic atom carrier
`At : Type u`.

## Main declarations

- **Support in an arena (Definition 18 & Figure 2)**: `ArenaSupportsFormula`,
  `ArenaSupportsFormula.mono`, `ArenaSupportsFormula.of_bot`, `ArenaSupportsFormula.or_of_left`,
  `ArenaSupportsFormula.or_of_right`, `ArenaSupports`, `arenaSupports_def`, `arenaSupports_empty`,
  `arenaSupports_of_nonempty`, `arenaSupports_iff_forall_extends`, `ArenaSupports.mono`,
  `arenaSupportsFormula_var`, `arenaSupportsFormula_bot`, `arenaSupportsFormula_bot_iff_forall_var`,
  `arenaSupportsFormula_and`, `arenaSupportsFormula_imp`, `arenaSupportsFormula_or`,
  `ArenaEntails`, `arenaEntails_def`, `arenaEntails_iff`.
- **Equivalence with B-eS and disjunction analysis (Corollary 19)**:
  `arenaSupportsFormula_iff_baseSupportsFormula_toBase`,
  `arenaSupportsFormula_toArena_iff_baseSupportsFormula`,
  `arenaSupports_iff_baseSupports_toBase`, `arenaSupports_toArena_iff_baseSupports`,
  `arenaEntails_iff_baseEntails`, `hasWinningStrategy_iff_arenaSupports_map_var`,
  `hasWinningStrategy_iff_arenaSupports_image_var`,
  `exists_arenaSupportsFormula_or_not_disjuncts`.
- **Direct soundness, simulation arena, and completeness (Theorem 21, Definition 22, Theorem 23,
  Corollary 20)**:
  `arenaEntails_of_njFinDeriv`, `Flattening.InSimArena`, `Flattening.simArena`,
  `Flattening.toBase_simArena`, `Flattening.toArena_simBase`,
  `Flattening.hasWinningStrategy_simArena_iff_baseDerivable_simBase`,
  `arenaSupportsFormula_flat_iff`, `njDeriv_sharp_of_hasWinningStrategy_simArena`,
  `njFinDeriv_sharp_of_hasWinningStrategy_simArena`, `njFinDeriv_of_arenaEntails`,
  `njFinDeriv_iff_arenaEntails`.

## Source correspondence

- `arxiv__2_.tex` (`arXiv:2607.13855v2`):
  - Definition 18 (`\label{def:support_in_arena}`, lines 1138–1146) & Figure 2
    (`\label{fig:arena-support}`, lines 1147–1173): `ArenaSupportsFormula`, `ArenaSupports`,
    `ArenaEntails` and their `@[simp]` clause characterizations.
  - Naive disjunction discussion (lines 1112–1116): `ArenaSupportsFormula.or_of_left`,
    `ArenaSupportsFormula.or_of_right`, `exists_arenaSupportsFormula_or_not_disjuncts`.
  - Corollary 19 (`\label{cor:supp_equivalence}`, lines 1181–1197):
    `arenaSupports_iff_baseSupports_toBase`, `arenaSupports_toArena_iff_baseSupports`.
  - Corollary 20 (`\label{cor:NJ_GeS_equivalence}`, lines 1202–1205):
    `njFinDeriv_iff_arenaEntails`.
  - Theorem 21 (`\label{thm:soundness}`, lines 1419–1422): `arenaEntails_of_njFinDeriv`.
  - Definition 22 (`\label{def:sim-arena}`, lines 1429–1489): `Flattening.InSimArena`,
    `Flattening.simArena`, `Flattening.mem_simArena_*`.
  - Theorem 23 (`\label{thm:completeness}`, lines 1500–1558): `Flattening.toBase_simArena`,
    `Flattening.toArena_simBase`, `arenaSupportsFormula_flat_iff`,
    `njFinDeriv_sharp_of_hasWinningStrategy_simArena`, `njFinDeriv_of_arenaEntails`.
-/

universe u

public section

namespace Papers.arxiv_2607_13855

/-! ### Support in an Arena (Definition 18 & Figure 2) -/

/-- Formula support relation `⊩'_A φ` in an atomic arena `A` (Figure 2). -/
def ArenaSupportsFormula {At : Type u} (A : AtomicArena At) : IntFormula At → Prop
  | .var p => HasWinningStrategy A ∅ p
  | .bot => ∀ p : At, HasWinningStrategy A ∅ p
  | .and φ ψ => ArenaSupportsFormula A φ ∧ ArenaSupportsFormula A ψ
  | .imp φ ψ =>
      ∀ ⦃B : AtomicArena At⦄, A ⊆ B → ArenaSupportsFormula B φ → ArenaSupportsFormula B ψ
  | .or φ ψ =>
      ∀ ⦃B : AtomicArena At⦄, A ⊆ B → ∀ p : At,
        (∀ ⦃C : AtomicArena At⦄, B ⊆ C → ArenaSupportsFormula C φ → HasWinningStrategy C ∅ p) →
        (∀ ⦃C : AtomicArena At⦄, B ⊆ C → ArenaSupportsFormula C ψ → HasWinningStrategy C ∅ p) →
        HasWinningStrategy B ∅ p

/-- Monotonicity (persistence) of `ArenaSupportsFormula` under arena extension `A ⊆ B`. -/
theorem ArenaSupportsFormula.mono {At : Type u} {A B : AtomicArena At} (hAB : A ⊆ B)
    {φ : IntFormula At} (h : ArenaSupportsFormula A φ) : ArenaSupportsFormula B φ := by
  induction φ with
  | var p => exact HasWinningStrategy.mono hAB h
  | bot => exact fun p ↦ HasWinningStrategy.mono hAB (h p)
  | and _ _ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | imp _ _ => exact fun _ hBC hCφ ↦ h (hAB.trans hBC) hCφ
  | or _ _ => exact fun _ hBC p hφ hψ ↦ h (hAB.trans hBC) p hφ hψ

/-- Ex falso for arena formula support: supporting `⊥` in `A` entails supporting any `φ`. -/
theorem ArenaSupportsFormula.of_bot {At : Type u} {A : AtomicArena At} (φ : IntFormula At)
    (hbot : ArenaSupportsFormula A .bot) : ArenaSupportsFormula A φ := by
  induction φ generalizing A with
  | var p => exact hbot p
  | bot => exact hbot
  | and _ _ ihφ ihψ => exact ⟨ihφ hbot, ihψ hbot⟩
  | imp _ _ _ ihψ => exact fun _ hAB _ ↦ ihψ (ArenaSupportsFormula.mono hAB hbot)
  | or _ _ => exact fun _ hAB p _ _ ↦ ArenaSupportsFormula.mono hAB hbot p

/-- Sufficiency of left disjunct for arena disjunction support (`⊩'_A φ → ⊩'_A φ ∨ ψ`). -/
theorem ArenaSupportsFormula.or_of_left {At : Type u} {A : AtomicArena At}
    {φ ψ : IntFormula At} (hφ : ArenaSupportsFormula A φ) :
    ArenaSupportsFormula A (.or φ ψ) := by
  exact fun _ hAB _ hL _ ↦ hL Set.Subset.rfl (hφ.mono hAB)

/-- Sufficiency of right disjunct for arena disjunction support (`⊩'_A ψ → ⊩'_A φ ∨ ψ`). -/
theorem ArenaSupportsFormula.or_of_right {At : Type u} {A : AtomicArena At}
    {φ ψ : IntFormula At} (hψ : ArenaSupportsFormula A ψ) :
    ArenaSupportsFormula A (.or φ ψ) := by
  exact fun _ hAB _ _ hR ↦ hR Set.Subset.rfl (hψ.mono hAB)

/-- Context support relation `Δ ⊩'_A φ` in an atomic arena `A` for a finite formula set `Δ`. -/
def ArenaSupports {At : Type u} (A : AtomicArena At) (Δ : Finset (IntFormula At))
    (φ : IntFormula At) : Prop := by
  classical
  exact if Δ = ∅ then ArenaSupportsFormula A φ
    else ∀ ⦃B : AtomicArena At⦄, A ⊆ B → (∀ ψ ∈ Δ, ArenaSupportsFormula B ψ) →
      ArenaSupportsFormula B φ

/-- Definitional unfolding of `ArenaSupports`. -/
lemma arenaSupports_def {At : Type u} (A : AtomicArena At) (Δ : Finset (IntFormula At))
    (φ : IntFormula At) :
    ArenaSupports A Δ φ =
      (by classical
      exact if Δ = ∅ then ArenaSupportsFormula A φ
        else ∀ ⦃B : AtomicArena At⦄, A ⊆ B → (∀ ψ ∈ Δ, ArenaSupportsFormula B ψ) →
          ArenaSupportsFormula B φ) := by
  rfl

/-- Arena support with empty antecedent `∅ ⊩'_A φ` coincides with `ArenaSupportsFormula A φ`. -/
@[simp] theorem arenaSupports_empty {At : Type u} {A : AtomicArena At} {φ : IntFormula At} :
    ArenaSupports A ∅ φ ↔ ArenaSupportsFormula A φ := by
  classical
  simp [arenaSupports_def]

/-- Clause `(Inf)`: characterization of `Δ ⊩'_A φ` for nonempty `Δ` via arena extensions. -/
@[simp] theorem arenaSupports_of_nonempty {At : Type u} {A : AtomicArena At}
    {Δ : Finset (IntFormula At)} {φ : IntFormula At} (hΔ : Δ.Nonempty) :
    ArenaSupports A Δ φ ↔
      ∀ ⦃B : AtomicArena At⦄, A ⊆ B → (∀ ψ ∈ Δ, ArenaSupportsFormula B ψ) →
        ArenaSupportsFormula B φ := by
  classical
  simp [arenaSupports_def, hΔ.ne_empty]

/-- Universal characterization of `ArenaSupports A Δ φ` valid for all finite contexts `Δ`. -/
theorem arenaSupports_iff_forall_extends {At : Type u} {A : AtomicArena At}
    {Δ : Finset (IntFormula At)} {φ : IntFormula At} :
    ArenaSupports A Δ φ ↔
      ∀ ⦃B : AtomicArena At⦄, A ⊆ B → (∀ ψ ∈ Δ, ArenaSupportsFormula B ψ) →
        ArenaSupportsFormula B φ := by
  by_cases hΔ : Δ = ∅
  · subst hΔ
    simp only [arenaSupports_empty, Finset.notMem_empty, false_implies, implies_true, true_implies]
    exact ⟨fun h _ hAB ↦ h.mono hAB, fun h ↦ h Set.Subset.rfl⟩
  · exact arenaSupports_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hΔ)

/-- Monotonicity (persistence) of `ArenaSupports` under arena extension `A ⊆ B`. -/
theorem ArenaSupports.mono {At : Type u} {A B : AtomicArena At} (hAB : A ⊆ B)
    {Δ : Finset (IntFormula At)} {φ : IntFormula At} (h : ArenaSupports A Δ φ) :
    ArenaSupports B Δ φ :=
  arenaSupports_iff_forall_extends.mpr fun _ hBC ↦
    arenaSupports_iff_forall_extends.mp h (hAB.trans hBC)

/-- Atomic clause `(At)` in Figure 2: `⊩'_A p` iff `▶_A p`. -/
@[simp] theorem arenaSupportsFormula_var {At : Type u} {A : AtomicArena At} {p : At} :
    ArenaSupportsFormula A (.var p) ↔ HasWinningStrategy A ∅ p := by
  exact Iff.rfl

/-- Falsum clause `(⊥)` in Figure 2: `⊩'_A ⊥` iff `▶_A p` for every atom `p`. -/
@[simp] theorem arenaSupportsFormula_bot {At : Type u} {A : AtomicArena At} :
    ArenaSupportsFormula A .bot ↔ ∀ p : At, HasWinningStrategy A ∅ p := by
  exact Iff.rfl

/-- Falsum clause `(⊥)` in Figure 2 written via atomic support: `⊩'_A ⊥` iff `∀ p, ⊩'_A p`. -/
theorem arenaSupportsFormula_bot_iff_forall_var {At : Type u} {A : AtomicArena At} :
    ArenaSupportsFormula A .bot ↔ ∀ p : At, ArenaSupportsFormula A (.var p) := by
  exact Iff.rfl

/-- Conjunction clause `(∧)` in Figure 2: `⊩'_A φ ∧ ψ` iff `⊩'_A φ` and `⊩'_A ψ`. -/
@[simp] theorem arenaSupportsFormula_and {At : Type u} {A : AtomicArena At}
    {φ ψ : IntFormula At} :
    ArenaSupportsFormula A (.and φ ψ) ↔ ArenaSupportsFormula A φ ∧ ArenaSupportsFormula A ψ := by
  exact Iff.rfl

/-- Implication clause `(→)` in Figure 2: `⊩'_A φ → ψ` iff `{φ} ⊩'_A ψ`. -/
@[simp] theorem arenaSupportsFormula_imp {At : Type u} {A : AtomicArena At}
    {φ ψ : IntFormula At} :
    ArenaSupportsFormula A (.imp φ ψ) ↔ ArenaSupports A {φ} ψ := by
  rw [arenaSupports_of_nonempty (Finset.singleton_nonempty φ)]
  simp [ArenaSupportsFormula]

/-- Disjunction clause `(∨)` in Figure 2: `⊩'_A φ ∨ ψ` iff for every `B ⊇ A` and atom `p`,
if `{φ} ⊩'_B p` and `{ψ} ⊩'_B p`, then `⊩'_B p`. -/
@[simp] theorem arenaSupportsFormula_or {At : Type u} {A : AtomicArena At}
    {φ ψ : IntFormula At} :
    ArenaSupportsFormula A (.or φ ψ) ↔
      ∀ ⦃B : AtomicArena At⦄, A ⊆ B → ∀ p : At,
        ArenaSupports B {φ} (.var p) → ArenaSupports B {ψ} (.var p) →
        ArenaSupportsFormula B (.var p) := by
  simp only [ArenaSupportsFormula, arenaSupports_of_nonempty (Finset.singleton_nonempty φ),
    arenaSupports_of_nonempty (Finset.singleton_nonempty ψ), Finset.mem_singleton, forall_eq]

/-- Game-extension semantic consequence `Γ ⊩' φ` (Definition 18): `Γ ⊩'_A φ` in every arena `A`. -/
def ArenaEntails {At : Type u} (Γ : Finset (IntFormula At)) (φ : IntFormula At) : Prop :=
  ∀ A : AtomicArena At, ArenaSupports A Γ φ

/-- Definitional unfolding of `ArenaEntails`. -/
lemma arenaEntails_def {At : Type u} (Γ : Finset (IntFormula At)) (φ : IntFormula At) :
    ArenaEntails Γ φ = ∀ A : AtomicArena At, ArenaSupports A Γ φ := by
  rfl

/-- Characterization of `ArenaEntails Γ φ`. -/
@[simp] theorem arenaEntails_iff {At : Type u} {Γ : Finset (IntFormula At)}
    {φ : IntFormula At} :
    ArenaEntails Γ φ ↔ ∀ A : AtomicArena At, ArenaSupports A Γ φ := by
  exact Iff.rfl

/-! ### Equivalence Between Arena Support and Base Support (Corollary 19) -/

/-- Formula-level equivalence (Corollary 19): `⊩'_A φ` iff `⊩_{toBase A} φ`. -/
theorem arenaSupportsFormula_iff_baseSupportsFormula_toBase {At : Type u}
    {A : AtomicArena At} {φ : IntFormula At} :
    ArenaSupportsFormula A φ ↔ BaseSupportsFormula (toBase A) φ := by
  induction φ generalizing A with
  | var p =>
      rw [arenaSupportsFormula_var, baseSupportsFormula_var]
      simpa using hasWinningStrategy_iff_baseDerivable_toBase (A := A) (S := ∅) (p := p)
  | bot =>
      rw [arenaSupportsFormula_bot, baseSupportsFormula_bot]
      exact forall_congr' fun p ↦ by
        simpa using hasWinningStrategy_iff_baseDerivable_toBase (A := A) (S := ∅) (p := p)
  | and φ ψ ihφ ihψ =>
      rw [arenaSupportsFormula_and, baseSupportsFormula_and]
      exact ihφ.and ihψ
  | imp φ ψ ihφ ihψ =>
      rw [arenaSupportsFormula_imp, baseSupportsFormula_imp,
        arenaSupports_of_nonempty (Finset.singleton_nonempty φ),
        baseSupports_of_nonempty (Finset.singleton_nonempty φ)]
      simp only [Finset.mem_singleton, forall_eq]
      constructor
      · intro h C hAC hCφ
        have hAB : A ⊆ toArena C := by
          rw [← toArena_toBase A]
          exact toArena_mono hAC
        have hBφ : ArenaSupportsFormula (toArena C) φ := by
          rw [ihφ, toBase_toArena]
          exact hCφ
        have hBψ := h hAB hBφ
        rwa [ihψ, toBase_toArena] at hBψ
      · intro h B hAB hBφ
        exact ihψ.mpr (h (toBase_mono hAB) (ihφ.mp hBφ))
  | or φ ψ ihφ ihψ =>
      rw [arenaSupportsFormula_or, baseSupportsFormula_or]
      constructor
      · intro h C hAC p hCφ hCψ
        have hAB : A ⊆ toArena C := by
          rw [← toArena_toBase A]
          exact toArena_mono hAC
        have hAφ : ArenaSupports (toArena C) {φ} (.var p) := by
          rw [arenaSupports_iff_forall_extends]
          intro D hCD hD
          have hCD' : C ⊆ toBase D := by
            rw [← toBase_toArena C]
            exact toBase_mono hCD
          have hBase := baseSupports_iff_forall_extends.mp hCφ hCD' fun θ hθ ↦ by
            rw [Finset.mem_singleton.mp hθ]
            exact ihφ.mp (hD φ (Finset.mem_singleton_self φ))
          rw [arenaSupportsFormula_var]
          exact hasWinningStrategy_iff_baseDerivable_toBase.mpr
            (by simpa using baseSupportsFormula_var.mp hBase)
        have hAψ : ArenaSupports (toArena C) {ψ} (.var p) := by
          rw [arenaSupports_iff_forall_extends]
          intro D hCD hD
          have hCD' : C ⊆ toBase D := by
            rw [← toBase_toArena C]
            exact toBase_mono hCD
          have hBase := baseSupports_iff_forall_extends.mp hCψ hCD' fun θ hθ ↦ by
            rw [Finset.mem_singleton.mp hθ]
            exact ihψ.mp (hD ψ (Finset.mem_singleton_self ψ))
          rw [arenaSupportsFormula_var]
          exact hasWinningStrategy_iff_baseDerivable_toBase.mpr
            (by simpa using baseSupportsFormula_var.mp hBase)
        have hAp := h hAB p hAφ hAψ
        rw [arenaSupportsFormula_var] at hAp
        rw [baseSupportsFormula_var]
        have hder := hasWinningStrategy_iff_baseDerivable_toBase.mp hAp
        rwa [toBase_toArena, Finset.coe_empty] at hder
      · intro h B hAB p hBφ hBψ
        have hCφ : BaseSupports (toBase B) {φ} (.var p) := by
          rw [baseSupports_iff_forall_extends]
          intro D hBD hD
          have hBD' : B ⊆ toArena D := by
            rw [← toArena_toBase B]
            exact toArena_mono hBD
          have hAr := arenaSupports_iff_forall_extends.mp hBφ hBD' fun θ hθ ↦ by
            rw [Finset.mem_singleton.mp hθ]
            refine ihφ.mpr ?_
            rw [toBase_toArena]
            exact hD φ (Finset.mem_singleton_self φ)
          rw [arenaSupportsFormula_var] at hAr
          rw [baseSupportsFormula_var]
          have hder := hasWinningStrategy_iff_baseDerivable_toBase.mp hAr
          rwa [toBase_toArena, Finset.coe_empty] at hder
        have hCψ : BaseSupports (toBase B) {ψ} (.var p) := by
          rw [baseSupports_iff_forall_extends]
          intro D hBD hD
          have hBD' : B ⊆ toArena D := by
            rw [← toArena_toBase B]
            exact toArena_mono hBD
          have hAr := arenaSupports_iff_forall_extends.mp hBψ hBD' fun θ hθ ↦ by
            rw [Finset.mem_singleton.mp hθ]
            refine ihψ.mpr ?_
            rw [toBase_toArena]
            exact hD ψ (Finset.mem_singleton_self ψ)
          rw [arenaSupportsFormula_var] at hAr
          rw [baseSupportsFormula_var]
          have hder := hasWinningStrategy_iff_baseDerivable_toBase.mp hAr
          rwa [toBase_toArena, Finset.coe_empty] at hder
        have hCp := h (toBase_mono hAB) p hCφ hCψ
        rw [baseSupportsFormula_var] at hCp
        rw [arenaSupportsFormula_var]
        exact hasWinningStrategy_iff_baseDerivable_toBase.mpr (by simpa using hCp)

/-- Formula-level equivalence (Corollary 19): `⊩'_{toArena B} φ` iff `⊩_B φ`. -/
theorem arenaSupportsFormula_toArena_iff_baseSupportsFormula {At : Type u}
    {B : Base At} {φ : IntFormula At} :
    ArenaSupportsFormula (toArena B) φ ↔ BaseSupportsFormula B φ := by
  rw [arenaSupportsFormula_iff_baseSupportsFormula_toBase, toBase_toArena]

/-- Context-level equivalence (Corollary 19, first part): `Γ ⊩'_A φ` iff `Γ ⊩_{toBase A} φ`. -/
theorem arenaSupports_iff_baseSupports_toBase {At : Type u}
    {A : AtomicArena At} {Γ : Finset (IntFormula At)} {φ : IntFormula At} :
    ArenaSupports A Γ φ ↔ BaseSupports (toBase A) Γ φ := by
  rw [arenaSupports_iff_forall_extends, baseSupports_iff_forall_extends]
  constructor
  · intro h C hAC hC
    have hAB : A ⊆ toArena C := by
      rw [← toArena_toBase A]
      exact toArena_mono hAC
    have hB := h hAB fun ψ hψ ↦ arenaSupportsFormula_toArena_iff_baseSupportsFormula.mpr (hC ψ hψ)
    exact arenaSupportsFormula_toArena_iff_baseSupportsFormula.mp hB
  · intro h B hAB hB
    exact arenaSupportsFormula_iff_baseSupportsFormula_toBase.mpr
      (h (toBase_mono hAB) fun ψ hψ ↦
        arenaSupportsFormula_iff_baseSupportsFormula_toBase.mp (hB ψ hψ))

/-- Context-level equivalence (Corollary 19, second part): `Γ ⊩'_{toArena B} φ` iff `Γ ⊩_B φ`. -/
theorem arenaSupports_toArena_iff_baseSupports {At : Type u}
    {B : Base At} {Γ : Finset (IntFormula At)} {φ : IntFormula At} :
    ArenaSupports (toArena B) Γ φ ↔ BaseSupports B Γ φ := by
  rw [arenaSupports_iff_baseSupports_toBase, toBase_toArena]

/-- Global semantic equivalence: `Γ ⊩' φ` in G-eS iff `Γ ⊩ φ` in Sandqvist's B-eS. -/
theorem arenaEntails_iff_baseEntails {At : Type u}
    {Γ : Finset (IntFormula At)} {φ : IntFormula At} :
    ArenaEntails Γ φ ↔ BaseEntails Γ φ := by
  rw [arenaEntails_iff, baseEntails_iff]
  exact ⟨fun h B ↦ arenaSupports_toArena_iff_baseSupports.mp (h (toArena B)),
    fun h A ↦ arenaSupports_iff_baseSupports_toBase.mpr (h (toBase A))⟩

/-- Atomic-arena characterization via `Finset.map`: `T ▶_A q` iff `T ⊩'_A q`. -/
theorem hasWinningStrategy_iff_arenaSupports_map_var {At : Type u}
    {A : AtomicArena At} {T : Finset At} {q : At} :
    HasWinningStrategy A T q ↔
      ArenaSupports A (T.map ⟨IntFormula.var, fun _ _ h ↦ IntFormula.var.inj h⟩) (.var q) := by
  rw [hasWinningStrategy_iff_baseDerivable_toBase, baseDerivable_iff_baseSupports_map_var,
    arenaSupports_iff_baseSupports_toBase]

/-- Atomic-arena characterization via `Finset.image`: `T ▶_A q` iff `T ⊩'_A q`. -/
theorem hasWinningStrategy_iff_arenaSupports_image_var {At : Type u} [DecidableEq At]
    {A : AtomicArena At} {T : Finset At} {q : At} :
    HasWinningStrategy A T q ↔ ArenaSupports A (T.image IntFormula.var) (.var q) := by
  rw [hasWinningStrategy_iff_baseDerivable_toBase, baseDerivable_iff_baseSupports_image_var,
    arenaSupports_iff_baseSupports_toBase]

/-- Non-necessity of the naive disjunction condition (Section 6, lines 1114–1116): there exists an
atomic arena `A` over `Bool` supporting `false ∨ true` while supporting neither disjunct. -/
theorem exists_arenaSupportsFormula_or_not_disjuncts :
    ∃ A : AtomicArena Bool,
      ArenaSupportsFormula A (.or (.var false) (.var true)) ∧
      ¬ ArenaSupportsFormula A (.var false) ∧
      ¬ ArenaSupportsFormula A (.var true) := by
  classical
  let ruleFor : Bool → BaseRule Bool := fun x ↦
    BaseRule.mk {BaseRule.mk {BaseRule.atom false} x, BaseRule.mk {BaseRule.atom true} x} x
  let B : Base Bool := { ρ | ∃ x : Bool, ρ = ruleFor x }
  have honly : ∀ (b : Bool) ⦃B₀ : Base Bool⦄ ⦃S : Set Bool⦄ ⦃q : Bool⦄,
      BaseDerivable B₀ S q → S = ∅ → B₀ ⊆ B ∪ {BaseRule.atom b} → q = b := by
    intro b B₀ S q hder
    induction hder with
    | ref hq =>
        intro hS
        subst hS
        cases hq
    | @app B₁ _ ρ hρ _ ih =>
        intro hS hsub
        rcases hsub hρ with ⟨x, rfl⟩ | hrb
        · have hπ : BaseRule.mk {BaseRule.atom b} x ∈ (ruleFor x).premisses := by
            simp only [ruleFor, BaseRule.premisses_mk]
            cases b with
            | false => simp
            | true => simp
          have hsub' : B₁ ∪ (↑(BaseRule.mk {BaseRule.atom b} x).premisses : Base Bool) ⊆
              B ∪ {BaseRule.atom b} := by
            rw [BaseRule.premisses_mk, Finset.coe_singleton]
            exact Set.union_subset hsub Set.subset_union_right
          have hxeq := ih (BaseRule.mk {BaseRule.atom b} x) hπ hS hsub'
          rw [BaseRule.conclusion_mk] at hxeq
          simpa [ruleFor] using hxeq
        · rw [Set.mem_singleton_iff.mp hrb, BaseRule.conclusion_atom]
  refine ⟨toArena B, ?_, ?_, ?_⟩
  · rw [arenaSupportsFormula_toArena_iff_baseSupportsFormula, baseSupportsFormula_or]
    intro C hBC x hF hT
    rw [baseSupportsFormula_var]
    have hruleC : ruleFor x ∈ C := hBC ⟨x, rfl⟩
    have hconc : (ruleFor x).conclusion = x := BaseRule.conclusion_mk _ x
    rw [← hconc]
    refine BaseDerivable.app (ruleFor x) hruleC fun π hπ ↦ ?_
    simp only [ruleFor, BaseRule.premisses_mk, Finset.mem_insert, Finset.mem_singleton] at hπ
    rcases hπ with rfl | rfl
    · rw [BaseRule.premisses_mk, Finset.coe_singleton, BaseRule.conclusion_mk]
      have hCF := baseSupports_iff_forall_extends.mp hF
        (Set.subset_union_left : C ⊆ C ∪ {BaseRule.atom false}) fun θ hθ ↦ by
        rcases Finset.mem_singleton.mp hθ with rfl
        exact baseSupportsFormula_var.mpr (BaseDerivable.of_atom_mem (Or.inr rfl))
      exact baseSupportsFormula_var.mp hCF
    · rw [BaseRule.premisses_mk, Finset.coe_singleton, BaseRule.conclusion_mk]
      have hCT := baseSupports_iff_forall_extends.mp hT
        (Set.subset_union_left : C ⊆ C ∪ {BaseRule.atom true}) fun θ hθ ↦ by
        rcases Finset.mem_singleton.mp hθ with rfl
        exact baseSupportsFormula_var.mpr (BaseDerivable.of_atom_mem (Or.inr rfl))
      exact baseSupportsFormula_var.mp hCT
  · rw [arenaSupportsFormula_toArena_iff_baseSupportsFormula, baseSupportsFormula_var]
    intro hF
    have hbad := honly true hF rfl Set.subset_union_left
    cases hbad
  · rw [arenaSupportsFormula_toArena_iff_baseSupportsFormula, baseSupportsFormula_var]
    intro hT
    have hbad := honly false hT rfl Set.subset_union_left
    cases hbad

/-! ### Direct Soundness of `NJ` for Game-Extension Semantics (Theorem 21) -/

private lemma arenaSupportsFormula_orElim {At : Type u} {φ ψ χ : IntFormula At} :
    ∀ {A : AtomicArena At}, ArenaSupportsFormula A (.or φ ψ) →
      (∀ ⦃B : AtomicArena At⦄, A ⊆ B → ArenaSupportsFormula B φ → ArenaSupportsFormula B χ) →
      (∀ ⦃B : AtomicArena At⦄, A ⊆ B → ArenaSupportsFormula B ψ → ArenaSupportsFormula B χ) →
      ArenaSupportsFormula A χ := by
  induction χ with
  | var p =>
      intro A hOr hφ hψ
      exact hOr Set.Subset.rfl p hφ hψ
  | bot =>
      intro A hOr hφ hψ p
      exact hOr Set.Subset.rfl p
        (fun _ hAB hBφ ↦ hφ hAB hBφ p)
        (fun _ hAB hBψ ↦ hψ hAB hBψ p)
  | and χ₁ χ₂ ih₁ ih₂ =>
      intro A hOr hφ hψ
      exact ⟨ih₁ hOr (fun _ hAB hBφ ↦ (hφ hAB hBφ).1) (fun _ hAB hBψ ↦ (hψ hAB hBψ).1),
        ih₂ hOr (fun _ hAB hBφ ↦ (hφ hAB hBφ).2) (fun _ hAB hBψ ↦ (hψ hAB hBψ).2)⟩
  | imp χ₁ χ₂ _ ih₂ =>
      intro A hOr hφ hψ B hAB hBχ₁
      exact ih₂ (hOr.mono hAB)
        (fun _ hBC hCφ ↦ hφ (hAB.trans hBC) hCφ Set.Subset.rfl (hBχ₁.mono hBC))
        (fun _ hBC hCψ ↦ hψ (hAB.trans hBC) hCψ Set.Subset.rfl (hBχ₁.mono hBC))
  | or χ₁ χ₂ _ _ =>
      intro A hOr hφ hψ B hAB p h₁ h₂
      refine hOr hAB p ?_ ?_
      · intro C hBC hCφ
        exact hφ (hAB.trans hBC) hCφ Set.Subset.rfl p
          (fun _ hCD hD₁ ↦ h₁ (hBC.trans hCD) hD₁)
          (fun _ hCD hD₂ ↦ h₂ (hBC.trans hCD) hD₂)
      · intro C hBC hCψ
        exact hψ (hAB.trans hBC) hCψ Set.Subset.rfl p
          (fun _ hCD hD₁ ↦ h₁ (hBC.trans hCD) hD₁)
          (fun _ hCD hD₂ ↦ h₂ (hBC.trans hCD) hD₂)

/-- Direct soundness of `NJ` for game-extension semantics (Theorem 21):
if `Γ ⊢_NJ φ`, then `Γ ⊩' φ`. -/
theorem arenaEntails_of_njFinDeriv {At : Type u} {Γ : Finset (IntFormula At)}
    {φ : IntFormula At} (h : NJFinDeriv Γ φ) : ArenaEntails Γ φ := by
  have hgen : ∀ ⦃Δ : Set (IntFormula At)⦄ ⦃ψ : IntFormula At⦄,
      NJDeriv Δ ψ → ∀ ⦃A : AtomicArena At⦄, (∀ θ ∈ Δ, ArenaSupportsFormula A θ) →
      ArenaSupportsFormula A ψ := by
    intro Δ ψ hderiv
    induction hderiv with
    | hyp hmem =>
        intro A hA
        exact hA _ hmem
    | @botElim _ ψ _ ih =>
        intro A hA
        exact ArenaSupportsFormula.of_bot ψ (ih hA)
    | andIntro _ _ ih₁ ih₂ =>
        intro A hA
        exact ⟨ih₁ hA, ih₂ hA⟩
    | andElimLeft _ ih =>
        intro A hA
        exact (ih hA).1
    | andElimRight _ ih =>
        intro A hA
        exact (ih hA).2
    | orIntroLeft _ ih =>
        intro A hA
        exact ArenaSupportsFormula.or_of_left (ih hA)
    | orIntroRight _ ih =>
        intro A hA
        exact ArenaSupportsFormula.or_of_right (ih hA)
    | orElim _ _ _ ih₀ ih₁ ih₂ =>
        intro A hA
        refine arenaSupportsFormula_orElim (ih₀ hA) ?_ ?_
        · intro B hAB hBφ
          refine ih₁ fun θ hθ ↦ ?_
          rcases Set.mem_insert_iff.mp hθ with rfl | hθΔ
          · exact hBφ
          · exact (hA θ hθΔ).mono hAB
        · intro B hAB hBψ
          refine ih₂ fun θ hθ ↦ ?_
          rcases Set.mem_insert_iff.mp hθ with rfl | hθΔ
          · exact hBψ
          · exact (hA θ hθΔ).mono hAB
    | impIntro _ ih =>
        intro A hA B hAB hBφ
        refine ih fun θ hθ ↦ ?_
        rcases Set.mem_insert_iff.mp hθ with rfl | hθΔ
        · exact hBφ
        · exact (hA θ hθΔ).mono hAB
    | impElim _ _ ih₁ ih₂ =>
        intro A hA
        exact ih₂ hA Set.Subset.rfl (ih₁ hA)
  rw [arenaEntails_iff]
  intro A
  refine arenaSupports_iff_forall_extends.mpr fun B _ hB ↦ ?_
  exact hgen (njFinDeriv_iff.mp h) fun θ hθ ↦ hB θ (Finset.mem_coe.mp hθ)

/-! ### Simulation Arena `ℕ` (Definition 22) and Direct Completeness (Theorem 23) -/

private lemma toBaseTree_mk_singleton_leaf {At : Type u} (a b : At) :
    toBaseTree (AtomicTree.mk a {AtomicTree.leaf b}) = BaseRule.mk {BaseRule.atom b} a := by
  apply BaseRule.ext
  · ext ρ
    rw [mem_premisses_toBaseTree_iff, AtomicTree.children_mk, BaseRule.premisses_mk]
    simp [eq_comm]
  · simp

private lemma toArenaRule_mk_singleton_atom {At : Type u} (a b : At) :
    toArenaRule (BaseRule.mk {BaseRule.atom b} a) = AtomicTree.mk a {AtomicTree.leaf b} := by
  rw [← toBaseTree_mk_singleton_leaf a b, toArenaRule_toBaseTree]

namespace Flattening

variable {At : Type u} {Θ : Finset (IntFormula At)} (F : Flattening At Θ)

/-- Inductive membership predicate characterizing the atomic trees of the simulation arena `ℕ`
(Definition 22). -/
inductive InSimArena : AtomicTree At → Prop where
  /-- Conjunction introduction tree `[(φ ∧ ψ)^\flat [φ^\flat] [ψ^\flat]]` for `φ ∧ ψ ∈ Θ`. -/
  | andI {φ ψ} : .and φ ψ ∈ Θ → ∀ {cs : Finset (AtomicTree At)},
      (∀ U, U ∈ cs ↔ U = AtomicTree.leaf (F.flat φ) ∨ U = AtomicTree.leaf (F.flat ψ)) →
      InSimArena (AtomicTree.mk (F.flat (.and φ ψ)) cs)
  /-- Conjunction left-elimination tree `[φ^\flat [(φ ∧ ψ)^\flat]]` for `φ ∧ ψ ∈ Θ`. -/
  | andEL {φ ψ} : .and φ ψ ∈ Θ →
      InSimArena (AtomicTree.mk (F.flat φ) {AtomicTree.leaf (F.flat (.and φ ψ))})
  /-- Conjunction right-elimination tree `[ψ^\flat [(φ ∧ ψ)^\flat]]` for `φ ∧ ψ ∈ Θ`. -/
  | andER {φ ψ} : .and φ ψ ∈ Θ →
      InSimArena (AtomicTree.mk (F.flat ψ) {AtomicTree.leaf (F.flat (.and φ ψ))})
  /-- Implication introduction tree `[(φ → ψ)^\flat [ψ^\flat [φ^\flat]]]` for `φ → ψ ∈ Θ`. -/
  | impI {φ ψ} : .imp φ ψ ∈ Θ →
      InSimArena (AtomicTree.mk (F.flat (.imp φ ψ))
        {AtomicTree.mk (F.flat ψ) {AtomicTree.leaf (F.flat φ)}})
  /-- Implication elimination tree `[ψ^\flat [(φ → ψ)^\flat] [φ^\flat]]` for `φ → ψ ∈ Θ`. -/
  | impE {φ ψ} : .imp φ ψ ∈ Θ → ∀ {cs : Finset (AtomicTree At)},
      (∀ U, U ∈ cs ↔ U = AtomicTree.leaf (F.flat φ) ∨ U = AtomicTree.leaf (F.flat (.imp φ ψ))) →
      InSimArena (AtomicTree.mk (F.flat ψ) cs)
  /-- Disjunction left-introduction tree `[(φ ∨ ψ)^\flat [φ^\flat]]` for `φ ∨ ψ ∈ Θ`. -/
  | orIL {φ ψ} : .or φ ψ ∈ Θ →
      InSimArena (AtomicTree.mk (F.flat (.or φ ψ)) {AtomicTree.leaf (F.flat φ)})
  /-- Disjunction right-introduction tree `[(φ ∨ ψ)^\flat [ψ^\flat]]` for `φ ∨ ψ ∈ Θ`. -/
  | orIR {φ ψ} : .or φ ψ ∈ Θ →
      InSimArena (AtomicTree.mk (F.flat (.or φ ψ)) {AtomicTree.leaf (F.flat ψ)})
  /-- Disjunction elimination continuation tree `[p [(φ ∨ ψ)^\flat] [p [φ^\flat]] [p [ψ^\flat]]]`
  for `φ ∨ ψ ∈ Θ` and arbitrary continuation atom `p : At`. -/
  | orE {φ ψ} : .or φ ψ ∈ Θ → ∀ (p : At) {cs : Finset (AtomicTree At)},
      (∀ U, U ∈ cs ↔ U = AtomicTree.leaf (F.flat (.or φ ψ)) ∨
        U = AtomicTree.mk p {AtomicTree.leaf (F.flat φ)} ∨
        U = AtomicTree.mk p {AtomicTree.leaf (F.flat ψ)}) →
      InSimArena (AtomicTree.mk p cs)
  /-- Falsum elimination tree `[p [⊥^\flat]]` for `⊥ ∈ Θ` and arbitrary atom `p : At`. -/
  | botE : .bot ∈ Θ → ∀ p : At,
      InSimArena (AtomicTree.mk p {AtomicTree.leaf (F.flat .bot)})

/-- The simulation arena `ℕ` associated with the flattening `F` (Definition 22). -/
def simArena : AtomicArena At := { T | F.InSimArena T }

/-- Definitional unfolding of `Flattening.simArena`. -/
lemma simArena_def : F.simArena = { T | F.InSimArena T } := by
  rfl

/-- Membership characterization for `F.simArena`. -/
@[simp] theorem mem_simArena_iff {F : Flattening At Θ} {T : AtomicTree At} :
    T ∈ F.simArena ↔ F.InSimArena T := by
  exact Iff.rfl

/-- Conjunction introduction tree belongs to `F.simArena` whenever `φ ∧ ψ ∈ Θ`. -/
theorem mem_simArena_andI [DecidableEq (AtomicTree At)] {φ ψ : IntFormula At}
    (h : .and φ ψ ∈ Θ) :
    AtomicTree.mk (F.flat (.and φ ψ))
      {AtomicTree.leaf (F.flat φ), AtomicTree.leaf (F.flat ψ)} ∈ F.simArena := by
  exact .andI h (by simp)

/-- Conjunction left-elimination tree belongs to `F.simArena` whenever `φ ∧ ψ ∈ Θ`. -/
theorem mem_simArena_andEL {φ ψ : IntFormula At} (h : .and φ ψ ∈ Θ) :
    AtomicTree.mk (F.flat φ) {AtomicTree.leaf (F.flat (.and φ ψ))} ∈ F.simArena := by
  exact .andEL h

/-- Conjunction right-elimination tree belongs to `F.simArena` whenever `φ ∧ ψ ∈ Θ`. -/
theorem mem_simArena_andER {φ ψ : IntFormula At} (h : .and φ ψ ∈ Θ) :
    AtomicTree.mk (F.flat ψ) {AtomicTree.leaf (F.flat (.and φ ψ))} ∈ F.simArena := by
  exact .andER h

/-- Implication introduction tree belongs to `F.simArena` whenever `φ → ψ ∈ Θ`. -/
theorem mem_simArena_impI {φ ψ : IntFormula At} (h : .imp φ ψ ∈ Θ) :
    AtomicTree.mk (F.flat (.imp φ ψ))
      {AtomicTree.mk (F.flat ψ) {AtomicTree.leaf (F.flat φ)}} ∈ F.simArena := by
  exact .impI h

/-- Implication elimination tree belongs to `F.simArena` whenever `φ → ψ ∈ Θ`. -/
theorem mem_simArena_impE [DecidableEq (AtomicTree At)] {φ ψ : IntFormula At}
    (h : .imp φ ψ ∈ Θ) :
    AtomicTree.mk (F.flat ψ)
      {AtomicTree.leaf (F.flat φ), AtomicTree.leaf (F.flat (.imp φ ψ))} ∈ F.simArena := by
  exact .impE h (by simp)

/-- Disjunction left-introduction tree belongs to `F.simArena` whenever `φ ∨ ψ ∈ Θ`. -/
theorem mem_simArena_orIL {φ ψ : IntFormula At} (h : .or φ ψ ∈ Θ) :
    AtomicTree.mk (F.flat (.or φ ψ)) {AtomicTree.leaf (F.flat φ)} ∈ F.simArena := by
  exact .orIL h

/-- Disjunction right-introduction tree belongs to `F.simArena` whenever `φ ∨ ψ ∈ Θ`. -/
theorem mem_simArena_orIR {φ ψ : IntFormula At} (h : .or φ ψ ∈ Θ) :
    AtomicTree.mk (F.flat (.or φ ψ)) {AtomicTree.leaf (F.flat ψ)} ∈ F.simArena := by
  exact .orIR h

/-- Disjunction elimination continuation tree belongs to `F.simArena` whenever `φ ∨ ψ ∈ Θ`. -/
theorem mem_simArena_orE [DecidableEq (AtomicTree At)] {φ ψ : IntFormula At}
    (h : .or φ ψ ∈ Θ) (p : At) :
    AtomicTree.mk p {AtomicTree.leaf (F.flat (.or φ ψ)),
      AtomicTree.mk p {AtomicTree.leaf (F.flat φ)},
      AtomicTree.mk p {AtomicTree.leaf (F.flat ψ)}} ∈ F.simArena := by
  exact .orE h p (by simp)

/-- Falsum elimination tree belongs to `F.simArena` whenever `⊥ ∈ Θ`. -/
theorem mem_simArena_botE (h : .bot ∈ Θ) (p : At) :
    AtomicTree.mk p {AtomicTree.leaf (F.flat .bot)} ∈ F.simArena := by
  exact .botE h p

private lemma toBaseTree_mem_simBase_of_inSimArena {T : AtomicTree At}
    (hT : F.InSimArena T) : toBaseTree T ∈ F.simBase := by
  rw [mem_simBase_iff]
  cases hT with
  | @andI φ ψ h cs hcs =>
      have heq : toBaseTree (AtomicTree.mk (F.flat (.and φ ψ)) cs) =
          BaseRule.mk (toBaseTree (AtomicTree.mk (F.flat (.and φ ψ)) cs)).premisses
            (F.flat (.and φ ψ)) := by
        conv_lhs => rw [← BaseRule.mk_premisses_conclusion (toBaseTree _)]
        simp
      rw [heq]
      refine InSimBase.andI h fun π ↦ ?_
      rw [mem_premisses_toBaseTree_iff, AtomicTree.children_mk]
      constructor
      · rintro ⟨U, hU, rfl⟩
        rcases (hcs U).mp hU with rfl | rfl
        · exact Or.inl (toBaseTree_leaf _)
        · exact Or.inr (toBaseTree_leaf _)
      · rintro (rfl | rfl)
        · exact ⟨AtomicTree.leaf (F.flat φ), (hcs _).mpr (Or.inl rfl), toBaseTree_leaf _⟩
        · exact ⟨AtomicTree.leaf (F.flat ψ), (hcs _).mpr (Or.inr rfl), toBaseTree_leaf _⟩
  | andEL h =>
      rw [toBaseTree_mk_singleton_leaf]
      exact InSimBase.andEL h
  | andER h =>
      rw [toBaseTree_mk_singleton_leaf]
      exact InSimBase.andER h
  | @impI φ ψ h =>
      have heq : toBaseTree (AtomicTree.mk (F.flat (.imp φ ψ))
            {AtomicTree.mk (F.flat ψ) {AtomicTree.leaf (F.flat φ)}}) =
          BaseRule.mk {BaseRule.mk {BaseRule.atom (F.flat φ)} (F.flat ψ)}
            (F.flat (.imp φ ψ)) := by
        apply BaseRule.ext
        · ext ρ
          rw [mem_premisses_toBaseTree_iff, AtomicTree.children_mk, BaseRule.premisses_mk]
          simp [toBaseTree_mk_singleton_leaf, eq_comm]
        · simp
      rw [heq]
      exact InSimBase.impI h
  | @impE φ ψ h cs hcs =>
      have heq : toBaseTree (AtomicTree.mk (F.flat ψ) cs) =
          BaseRule.mk (toBaseTree (AtomicTree.mk (F.flat ψ) cs)).premisses (F.flat ψ) := by
        conv_lhs => rw [← BaseRule.mk_premisses_conclusion (toBaseTree _)]
        simp
      rw [heq]
      refine InSimBase.impE h fun π ↦ ?_
      rw [mem_premisses_toBaseTree_iff, AtomicTree.children_mk]
      constructor
      · rintro ⟨U, hU, rfl⟩
        rcases (hcs U).mp hU with rfl | rfl
        · exact Or.inl (toBaseTree_leaf _)
        · exact Or.inr (toBaseTree_leaf _)
      · rintro (rfl | rfl)
        · exact ⟨AtomicTree.leaf (F.flat φ), (hcs _).mpr (Or.inl rfl), toBaseTree_leaf _⟩
        · exact ⟨AtomicTree.leaf (F.flat (.imp φ ψ)), (hcs _).mpr (Or.inr rfl), toBaseTree_leaf _⟩
  | orIL h =>
      rw [toBaseTree_mk_singleton_leaf]
      exact InSimBase.orIL h
  | orIR h =>
      rw [toBaseTree_mk_singleton_leaf]
      exact InSimBase.orIR h
  | @orE φ ψ h p cs hcs =>
      have heq : toBaseTree (AtomicTree.mk p cs) =
          BaseRule.mk (toBaseTree (AtomicTree.mk p cs)).premisses p := by
        conv_lhs => rw [← BaseRule.mk_premisses_conclusion (toBaseTree _)]
        simp
      rw [heq]
      refine InSimBase.orE h p fun π ↦ ?_
      rw [mem_premisses_toBaseTree_iff, AtomicTree.children_mk]
      constructor
      · rintro ⟨U, hU, rfl⟩
        rcases (hcs U).mp hU with rfl | rfl | rfl
        · exact Or.inl (toBaseTree_leaf _)
        · exact Or.inr (Or.inl (toBaseTree_mk_singleton_leaf _ _))
        · exact Or.inr (Or.inr (toBaseTree_mk_singleton_leaf _ _))
      · rintro (rfl | rfl | rfl)
        · exact ⟨AtomicTree.leaf (F.flat (.or φ ψ)), (hcs _).mpr (Or.inl rfl), toBaseTree_leaf _⟩
        · exact ⟨AtomicTree.mk p {AtomicTree.leaf (F.flat φ)},
            (hcs _).mpr (Or.inr (Or.inl rfl)), toBaseTree_mk_singleton_leaf _ _⟩
        · exact ⟨AtomicTree.mk p {AtomicTree.leaf (F.flat ψ)},
            (hcs _).mpr (Or.inr (Or.inr rfl)), toBaseTree_mk_singleton_leaf _ _⟩
  | botE h p =>
      rw [toBaseTree_mk_singleton_leaf]
      exact InSimBase.botE h p

private lemma toArenaRule_mem_simArena_of_inSimBase {ρ : BaseRule At}
    (hρ : F.InSimBase ρ) : toArenaRule ρ ∈ F.simArena := by
  rw [mem_simArena_iff]
  cases hρ with
  | @andI φ ψ h s hs =>
      have heq : toArenaRule (BaseRule.mk s (F.flat (.and φ ψ))) =
          AtomicTree.mk (F.flat (.and φ ψ))
            (toArenaRule (BaseRule.mk s (F.flat (.and φ ψ)))).children := by
        conv_lhs => rw [← AtomicTree.mk_label_children (toArenaRule _)]
        simp
      rw [heq]
      refine InSimArena.andI h fun U ↦ ?_
      rw [mem_children_toArenaRule_iff, BaseRule.premisses_mk]
      constructor
      · rintro ⟨π, hπ, rfl⟩
        rcases (hs π).mp hπ with rfl | rfl
        · exact Or.inl (toArenaRule_atom _)
        · exact Or.inr (toArenaRule_atom _)
      · rintro (rfl | rfl)
        · exact ⟨BaseRule.atom (F.flat φ), (hs _).mpr (Or.inl rfl), toArenaRule_atom _⟩
        · exact ⟨BaseRule.atom (F.flat ψ), (hs _).mpr (Or.inr rfl), toArenaRule_atom _⟩
  | andEL h =>
      rw [toArenaRule_mk_singleton_atom]
      exact InSimArena.andEL h
  | andER h =>
      rw [toArenaRule_mk_singleton_atom]
      exact InSimArena.andER h
  | @impI φ ψ h =>
      have heq : toArenaRule (BaseRule.mk {BaseRule.mk {BaseRule.atom (F.flat φ)} (F.flat ψ)}
            (F.flat (.imp φ ψ))) =
          AtomicTree.mk (F.flat (.imp φ ψ))
            {AtomicTree.mk (F.flat ψ) {AtomicTree.leaf (F.flat φ)}} := by
        apply AtomicTree.ext
        · simp
        · ext U
          rw [mem_children_toArenaRule_iff, BaseRule.premisses_mk, AtomicTree.children_mk]
          simp [toArenaRule_mk_singleton_atom, eq_comm]
      rw [heq]
      exact InSimArena.impI h
  | @impE φ ψ h s hs =>
      have heq : toArenaRule (BaseRule.mk s (F.flat ψ)) =
          AtomicTree.mk (F.flat ψ) (toArenaRule (BaseRule.mk s (F.flat ψ))).children := by
        conv_lhs => rw [← AtomicTree.mk_label_children (toArenaRule _)]
        simp
      rw [heq]
      refine InSimArena.impE h fun U ↦ ?_
      rw [mem_children_toArenaRule_iff, BaseRule.premisses_mk]
      constructor
      · rintro ⟨π, hπ, rfl⟩
        rcases (hs π).mp hπ with rfl | rfl
        · exact Or.inl (toArenaRule_atom _)
        · exact Or.inr (toArenaRule_atom _)
      · rintro (rfl | rfl)
        · exact ⟨BaseRule.atom (F.flat φ), (hs _).mpr (Or.inl rfl), toArenaRule_atom _⟩
        · exact ⟨BaseRule.atom (F.flat (.imp φ ψ)), (hs _).mpr (Or.inr rfl), toArenaRule_atom _⟩
  | orIL h =>
      rw [toArenaRule_mk_singleton_atom]
      exact InSimArena.orIL h
  | orIR h =>
      rw [toArenaRule_mk_singleton_atom]
      exact InSimArena.orIR h
  | @orE φ ψ h p s hs =>
      have heq : toArenaRule (BaseRule.mk s p) =
          AtomicTree.mk p (toArenaRule (BaseRule.mk s p)).children := by
        conv_lhs => rw [← AtomicTree.mk_label_children (toArenaRule _)]
        simp
      rw [heq]
      refine InSimArena.orE h p fun U ↦ ?_
      rw [mem_children_toArenaRule_iff, BaseRule.premisses_mk]
      constructor
      · rintro ⟨π, hπ, rfl⟩
        rcases (hs π).mp hπ with rfl | rfl | rfl
        · exact Or.inl (toArenaRule_atom _)
        · exact Or.inr (Or.inl (toArenaRule_mk_singleton_atom _ _))
        · exact Or.inr (Or.inr (toArenaRule_mk_singleton_atom _ _))
      · rintro (rfl | rfl | rfl)
        · exact ⟨BaseRule.atom (F.flat (.or φ ψ)), (hs _).mpr (Or.inl rfl), toArenaRule_atom _⟩
        · exact ⟨BaseRule.mk {BaseRule.atom (F.flat φ)} p,
            (hs _).mpr (Or.inr (Or.inl rfl)), toArenaRule_mk_singleton_atom _ _⟩
        · exact ⟨BaseRule.mk {BaseRule.atom (F.flat ψ)} p,
            (hs _).mpr (Or.inr (Or.inr rfl)), toArenaRule_mk_singleton_atom _ _⟩
  | botE h p =>
      rw [toArenaRule_mk_singleton_atom]
      exact InSimArena.botE h p

/-- Translating the simulation arena `ℕ` yields Sandqvist's simulation base `𝒩`
(`Base(ℕ) = 𝒩`, Appendix C, line 1540). -/
@[simp] theorem toBase_simArena : toBase F.simArena = F.simBase := by
  ext ρ
  rw [mem_toBase_iff]
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact F.toBaseTree_mem_simBase_of_inSimArena (mem_simArena_iff.mp hT)
  · intro hρ
    exact ⟨toArenaRule ρ, F.toArenaRule_mem_simArena_of_inSimBase (mem_simBase_iff.mp hρ),
      toBaseTree_toArenaRule ρ⟩

/-- Translating Sandqvist's simulation base `𝒩` yields the simulation arena `ℕ`
(`Arena(𝒩) = ℕ`, Appendix C, line 1540). -/
@[simp] theorem toArena_simBase : toArena F.simBase = F.simArena := by
  rw [← F.toBase_simArena, toArena_toBase]

/-- Winning strategies in the simulation arena `ℕ` coincide with atomic derivability in
Sandqvist's simulation base `𝒩` (`S ▶_ℕ p ↔ S ⊢_𝒩 p`, Appendix C, lines 1549–1550). -/
theorem hasWinningStrategy_simArena_iff_baseDerivable_simBase {S : Finset At} {p : At} :
    HasWinningStrategy F.simArena S p ↔ BaseDerivable F.simBase (↑S) p := by
  rw [hasWinningStrategy_iff_baseDerivable_toBase, F.toBase_simArena]

end Flattening

/-- Property `(†*)` (Appendix C, line 1554): for every `γ ∈ Θ` and every arena `B ⊇ F.simArena`,
`⊩'_B γ^\flat` iff `⊩'_B γ`. -/
theorem arenaSupportsFormula_flat_iff {At : Type u} {Θ : Finset (IntFormula At)}
    (F : Flattening At Θ) {γ : IntFormula At} (hγ : γ ∈ Θ) {B : AtomicArena At}
    (hB : F.simArena ⊆ B) :
    ArenaSupportsFormula B (.var (F.flat γ)) ↔ ArenaSupportsFormula B γ := by
  rw [arenaSupportsFormula_iff_baseSupportsFormula_toBase,
    arenaSupportsFormula_iff_baseSupportsFormula_toBase]
  have hNB : F.simBase ⊆ toBase B := by
    rw [← F.toBase_simArena]
    exact toBase_mono hB
  exact baseSupportsFormula_flat_iff F hγ hNB

/-- Property `(‡*)` (Appendix C, line 1555): every winning strategy `P ▶_ℕ q` in `F.simArena`
sharpens to an `NJ` derivation `P^\natural ⊢_NJ q^\natural`. -/
theorem njDeriv_sharp_of_hasWinningStrategy_simArena {At : Type u} {Θ : Finset (IntFormula At)}
    (F : Flattening At Θ) {P : Finset At} {q : At}
    (h : HasWinningStrategy F.simArena P q) :
    NJDeriv (F.sharp '' (↑P : Set At)) (F.sharp q) :=
  njDeriv_sharp_of_baseDerivable_simBase F
    (F.hasWinningStrategy_simArena_iff_baseDerivable_simBase.mp h)

/-- Finite-context form of Property `(‡*)` (Appendix C, line 1555). -/
theorem njFinDeriv_sharp_of_hasWinningStrategy_simArena {At : Type u} [DecidableEq At]
    {Θ : Finset (IntFormula At)} (F : Flattening At Θ) {P : Finset At} {q : At}
    (h : HasWinningStrategy F.simArena P q) :
    NJFinDeriv (P.image F.sharp) (F.sharp q) := by
  rw [njFinDeriv_iff, Finset.coe_image]
  exact njDeriv_sharp_of_hasWinningStrategy_simArena F h

/-- Direct completeness of `NJ` for game-extension semantics (Theorem 23, lines 1500–1558): if
`Ξ ⊩' ζ` over an infinite atom carrier `At`,
then `Ξ ⊢_NJ ζ`. -/
theorem njFinDeriv_of_arenaEntails {At : Type u} [Infinite At]
    {Ξ : Finset (IntFormula At)} {ζ : IntFormula At} (h : ArenaEntails Ξ ζ) :
    NJFinDeriv Ξ ζ := by
  classical
  obtain ⟨Θ, hΞΘ, hζΘ, ⟨F⟩⟩ := exists_flattening Ξ ζ
  have hSupp :
      ArenaSupports F.simArena ((Ξ.image F.flat).image IntFormula.var) (.var (F.flat ζ)) :=
    arenaSupports_iff_forall_extends.mpr fun B hNB hB ↦
      (arenaSupportsFormula_flat_iff F hζΘ hNB).mpr
        (arenaSupports_iff_forall_extends.mp (arenaEntails_iff.mp h B) Set.Subset.rfl fun ξ hξ ↦
          (arenaSupportsFormula_flat_iff F (hΞΘ ξ hξ) hNB).mp
            (hB _ (Finset.mem_image.mpr ⟨F.flat ξ, Finset.mem_image_of_mem _ hξ, rfl⟩)))
  have hWin : HasWinningStrategy F.simArena (Ξ.image F.flat) (F.flat ζ) :=
    hasWinningStrategy_iff_arenaSupports_image_var.mpr hSupp
  have hNJ := njDeriv_sharp_of_hasWinningStrategy_simArena F hWin
  rw [F.sharp_flat hζΘ] at hNJ
  have hEq : F.sharp '' (↑(Ξ.image F.flat) : Set At) = (↑Ξ : Set (IntFormula At)) := by
    ext ψ
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
      rwa [F.sharp_flat (hΞΘ ξ hξ)]
    · intro hψ
      exact ⟨F.flat ψ, ⟨ψ, hψ, rfl⟩, F.sharp_flat (hΞΘ ψ hψ)⟩
  exact njFinDeriv_iff.mpr (hEq ▸ hNJ)

/-- Soundness and completeness of `NJ` for game-extension semantics (Corollary 20, lines
1202–1205): for any finite context `Γ` over an infinite
atom carrier `At`, `Γ ⊢_NJ φ` iff `Γ ⊩' φ`. -/
theorem njFinDeriv_iff_arenaEntails {At : Type u} [Infinite At]
    {Γ : Finset (IntFormula At)} {φ : IntFormula At} :
    NJFinDeriv Γ φ ↔ ArenaEntails Γ φ :=
  ⟨arenaEntails_of_njFinDeriv, njFinDeriv_of_arenaEntails⟩

end Papers.arxiv_2607_13855

end
