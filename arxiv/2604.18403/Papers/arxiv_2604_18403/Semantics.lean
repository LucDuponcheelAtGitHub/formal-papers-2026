module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Eugenio Orlandelli, "Nested
   Sequents for Horn-Characterizable Quantified Modal Logics with Equality via Reachability
   Rules", arXiv:2604.18403 (v1), https://arxiv.org/abs/2604.18403v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18403.SyntaxOps
public import Papers.arxiv_2604_18403.Prerequisites.Logic.Modal.PathConditions
public import PaperLib.Logic.Modal.Correspondence
public import Mathlib.Logic.Relation

/-!
# Normal Constant-Outer-Domain Frames, Models, and Semantic Properties

Formalization of the Kripke semantics of `arXiv:2604.18403v1` (`body-prelims2.tex:15-219`):
normal constant-outer-domain frames `Frame`, models `Model` with locally rigid constants,
the frame/domain conditions `FrameCond` (`serial`, `gpc n k`, `id`, `dd`, `cd`, `ne`),
consequence closure `FrameCond.closure`, satisfaction `Model.Satisfies`, validity
`ValidOnFrameClass`, `QML`, and Proposition 2.1 (`prop:eq-sat-global`).

## Main declarations

- `Papers.arxiv_2604_18403.Frame`, `Papers.arxiv_2604_18403.Model`: normal frames and models.
- `Papers.arxiv_2604_18403.FrameCond`, `FrameClass`, `FrameCond.closure`: frame conditions,
  frame classes, and consequence closure (`rmk:axs-closed-under-consequence`).
- `Papers.arxiv_2604_18403.Model.Satisfies`, `ValidOnFrameClass`, `QML`: satisfaction,
  validity, and quantified modal logics `Q°.K(C)`.
- `Papers.arxiv_2604_18403.prop_eq_sat_global_one`, `prop_eq_sat_global_two`:
  connected-submodel equivalence and global rigidity of equality literals (`prop:eq-sat-global`).

## Source correspondence

- `body-prelims2.tex:17-60` (`def:frame`, `def:model`): `Frame`, `Model`.
- `body-prelims2.tex:82-115` (Semantic Clauses): `Model.Satisfies`, `ValidOnFrameClass`,
  `Model.satisfies_existsPred_iff`.
- `body-prelims2.tex:117-128`: `Model.IsConnected`,
  `prop_eq_sat_global_one`, `prop_eq_sat_global_two`.
- `body-prelims2.tex:167-219` (`rmk:axs-closed-under-consequence`, `fig:axioms-related-conditions`):
  `FrameCond`, `FrameClass`, `FrameCond.closure`, `gpcSatisfied_gpcWord_iff`, `QML`.

## Formalization Notes

None in Section 2.1 semantics.
-/

namespace Papers.arxiv_2604_18403

universe u₁ u₂ u₃ w u

section FrameAndConditions

@[expose] public section

/-- A normal constant-outer-domain Kripke frame `⟨W, R, U, D⟩` (`def:frame`). -/
structure Frame : Type (max w u + 1) where
  /-- Nonempty carrier of worlds. -/
  W : Type w
  /-- Nonemptiness of the set of worlds. -/
  w_nonempty : Nonempty W
  /-- Accessibility relation on worlds. -/
  R : SetRel W W
  /-- Nonempty outer domain of possible objects. -/
  U : Type u
  /-- Nonemptiness of the outer domain. -/
  u_nonempty : Nonempty U
  /-- Inner domain `D w` of existing objects at each world `w`. -/
  D : W → Set U

/-- A normal model `⟨F, I⟩` based on frame `F` (`def:model`), with locally rigid constants. -/
structure Model.{w', u', v₂, v₃} (Con : Type v₂) (Rel : ℕ → Type v₃) extends Frame.{w', u'} where
  /-- Interpretation of `m`-ary predicates at each world. -/
  predInterp : W → {m : ℕ} → Rel m → Set (Fin m → U)
  /-- Interpretation of constants at each world. -/
  constInterp : W → Con → U
  /-- Local rigidity of constants along accessibility edges: `w R v → I_w(a) = I_v(a)`. -/
  constInterp_rigid : ∀ {w v : W} (a : Con), (w, v) ∈ R → constInterp w a = constInterp v a

/-- Frame and domain conditions from Figure 2 (`fig:axioms-related-conditions`). -/
inductive FrameCond : Type
  /-- Seriality `D`: `∀ w, ∃ u, w R u`. -/
  | serial : FrameCond
  /-- Generalized path condition `G(n, k)`: `∀ w u v, w Rⁿ u ∧ w Rᵏ v → u R v`. -/
  | gpc : ℕ → ℕ → FrameCond
  /-- Increasing inner domains `ID`: `∀ w v, w R v → D_w ⊆ D_v`. -/
  | id : FrameCond
  /-- Decreasing inner domains `DD`: `∀ w v, w R v → D_v ⊆ D_w`. -/
  | dd : FrameCond
  /-- Classical domains `CD`: `∀ w, D_w = U`. -/
  | cd : FrameCond
  /-- Non-empty inner domains `NE`: `∀ w, (D_w).Nonempty`. -/
  | ne : FrameCond
  deriving DecidableEq

end

public section

/-- Word `bwd^n ++ fwd^k` encoding generalized path condition `G(n, k)`. -/
def FrameCond.gpcWord (n k : ℕ) : SetRel.PathWord :=
  List.replicate n .bwd ++ List.replicate k .fwd

/-- Definitional expansion of `FrameCond.gpcWord`. -/
theorem FrameCond.gpcWord_def (n k : ℕ) :
    FrameCond.gpcWord n k = List.replicate n .bwd ++ List.replicate k .fwd := by
  conv_lhs => unfold FrameCond.gpcWord

/-- Increasing inner domains (`ID`): `∀ w v, w R v → D_w ⊆ D_v`. -/
def Frame.IsIncreasing (F : Frame.{w, u}) : Prop :=
  ∀ {w v : F.W}, (w, v) ∈ F.R → F.D w ⊆ F.D v

theorem Frame.isIncreasing_iff (F : Frame.{w, u}) :
    F.IsIncreasing ↔ ∀ {w v : F.W}, (w, v) ∈ F.R → F.D w ⊆ F.D v := by
  conv_lhs => unfold Frame.IsIncreasing

/-- Decreasing inner domains (`DD`): `∀ w v, w R v → D_v ⊆ D_w`. -/
def Frame.IsDecreasing (F : Frame.{w, u}) : Prop :=
  ∀ {w v : F.W}, (w, v) ∈ F.R → F.D v ⊆ F.D w

theorem Frame.isDecreasing_iff (F : Frame.{w, u}) :
    F.IsDecreasing ↔ ∀ {w v : F.W}, (w, v) ∈ F.R → F.D v ⊆ F.D w := by
  conv_lhs => unfold Frame.IsDecreasing

/-- Constant inner domains (`ID` and `DD`): `∀ w v, w R v → D_w = D_v`. -/
def Frame.IsConstantInner (F : Frame.{w, u}) : Prop :=
  ∀ {w v : F.W}, (w, v) ∈ F.R → F.D v = F.D w

theorem Frame.isConstantInner_iff (F : Frame.{w, u}) :
    F.IsConstantInner ↔ ∀ {w v : F.W}, (w, v) ∈ F.R → F.D v = F.D w := by
  conv_lhs => unfold Frame.IsConstantInner

/-- Classical domains (`CD`): `∀ w, D_w = Set.univ`. -/
def Frame.IsClassical (F : Frame.{w, u}) : Prop :=
  ∀ w : F.W, F.D w = Set.univ

theorem Frame.isClassical_iff (F : Frame.{w, u}) :
    F.IsClassical ↔ ∀ w : F.W, F.D w = Set.univ := by
  conv_lhs => unfold Frame.IsClassical

/-- Non-empty inner domains (`NE`): `∀ w, (F.D w).Nonempty`. -/
def Frame.IsNonEmpty (F : Frame.{w, u}) : Prop :=
  ∀ w : F.W, (F.D w).Nonempty

theorem Frame.isNonEmpty_iff (F : Frame.{w, u}) :
    F.IsNonEmpty ↔ ∀ w : F.W, (F.D w).Nonempty := by
  conv_lhs => unfold Frame.IsNonEmpty

/-- Varying inner domains: none of increasing, decreasing, constant, classical, or non-empty
domain conditions holds (`def:frame`). -/
def Frame.IsVarying (F : Frame.{w, u}) : Prop :=
  ¬ F.IsIncreasing ∧ ¬ F.IsDecreasing ∧ ¬ F.IsConstantInner ∧ ¬ F.IsClassical ∧ ¬ F.IsNonEmpty

theorem Frame.isVarying_iff (F : Frame.{w, u}) :
    F.IsVarying ↔
      ¬ F.IsIncreasing ∧ ¬ F.IsDecreasing ∧ ¬ F.IsConstantInner ∧
        ¬ F.IsClassical ∧ ¬ F.IsNonEmpty := by
  conv_lhs => unfold Frame.IsVarying

/-- Whether frame `F` satisfies a frame condition `c : FrameCond`. -/
def Frame.SatisfiesCond (F : Frame.{w, u}) : FrameCond → Prop
  | .serial => F.R.IsSerial
  | .gpc n k => F.R.GpcSatisfied (FrameCond.gpcWord n k)
  | .id => F.IsIncreasing
  | .dd => F.IsDecreasing
  | .cd => F.IsClassical
  | .ne => F.IsNonEmpty

@[simp] theorem Frame.satisfiesCond_serial (F : Frame.{w, u}) :
    F.SatisfiesCond .serial ↔ F.R.IsSerial := by conv_lhs => unfold Frame.SatisfiesCond
@[simp] theorem Frame.satisfiesCond_gpc (F : Frame.{w, u}) (n k : ℕ) :
    F.SatisfiesCond (.gpc n k) ↔ F.R.GpcSatisfied (FrameCond.gpcWord n k) := by
  conv_lhs => unfold Frame.SatisfiesCond
@[simp] theorem Frame.satisfiesCond_id (F : Frame.{w, u}) :
    F.SatisfiesCond .id ↔ F.IsIncreasing := by conv_lhs => unfold Frame.SatisfiesCond
@[simp] theorem Frame.satisfiesCond_dd (F : Frame.{w, u}) :
    F.SatisfiesCond .dd ↔ F.IsDecreasing := by conv_lhs => unfold Frame.SatisfiesCond
@[simp] theorem Frame.satisfiesCond_cd (F : Frame.{w, u}) :
    F.SatisfiesCond .cd ↔ F.IsClassical := by conv_lhs => unfold Frame.SatisfiesCond
@[simp] theorem Frame.satisfiesCond_ne (F : Frame.{w, u}) :
    F.SatisfiesCond .ne ↔ F.IsNonEmpty := by conv_lhs => unfold Frame.SatisfiesCond

/-- Relational powers `R^[n]` defined inductively via `SetRel.comp`. -/
def RelPow {W : Type w} (R : SetRel W W) : ℕ → SetRel W W
  | 0 => SetRel.id
  | k + 1 => SetRel.comp R (RelPow R k)

@[simp] theorem relPow_zero {W : Type w} (R : SetRel W W) : RelPow R 0 = SetRel.id := by
  conv_lhs => unfold RelPow

@[simp] theorem relPow_succ {W : Type w} (R : SetRel W W) (k : ℕ) :
    RelPow R (k + 1) = SetRel.comp R (RelPow R k) := by
  conv_lhs => unfold RelPow

/-- Word relation of `replicate k .fwd` equals `RelPow R k`. -/
theorem wordRel_replicate_fwd {W : Type w} (R : SetRel W W) (k : ℕ) :
    R.wordRel (List.replicate k .fwd) = RelPow R k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, SetRel.wordRel_cons, SetRel.letterRel_fwd, ih, relPow_succ]

/-- Word relation of `replicate n .bwd` equals `(RelPow R n).inv`. -/
theorem wordRel_replicate_bwd {W : Type w} (R : SetRel W W) (n : ℕ) :
    R.wordRel (List.replicate n .bwd) = (RelPow R n).inv := by
  have hconv : SetRel.PathWord.converse (List.replicate n .fwd) = List.replicate n .bwd := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, SetRel.PathWord.converse_cons, ih, SetRel.PathLetter.inv_fwd,
        ← List.replicate_succ', List.replicate_succ]
  rw [← hconv, SetRel.wordRel_converse, wordRel_replicate_fwd]

/-- Correspondence between `SetRel.GpcSatisfied (gpcWord n k)` and the textbook formulation
`∀ w u v, (w, u) ∈ R^n → (w, v) ∈ R^k → (u, v) ∈ R` (`body-prelims2.tex:172`). -/
theorem gpcSatisfied_gpcWord_iff {W : Type w} (R : SetRel W W) (n k : ℕ) :
    R.GpcSatisfied (FrameCond.gpcWord n k) ↔
      ∀ w u v : W, (w, u) ∈ RelPow R n → (w, v) ∈ RelPow R k → (u, v) ∈ R := by
  rw [SetRel.gpcSatisfied_iff_wordRel_subset, FrameCond.gpcWord_def, SetRel.wordRel_append,
    wordRel_replicate_bwd, wordRel_replicate_fwd]
  constructor
  · intro h w u v hwu hwv
    exact h ⟨w, hwu, hwv⟩
  · rintro h ⟨u, v⟩ ⟨w, hwu, hwv⟩
    exact h w u v hwu hwv

/-- The frame class `F(C)` of frames in universe `(w, u)` satisfying all conditions in `C`. -/
def FrameClass (C : Set FrameCond) : Set Frame.{w, u} :=
  {F | ∀ c ∈ C, F.SatisfiesCond c}

@[simp] theorem mem_frameClass_iff {C : Set FrameCond} {F : Frame.{w, u}} :
    F ∈ FrameClass.{w, u} C ↔ ∀ c ∈ C, F.SatisfiesCond c := by
  conv_lhs => unfold FrameClass
  rfl

/-- Consequence closure of `C` (`rmk:axs-closed-under-consequence`): all `c : FrameCond` valid
on every frame in `FrameClass.{w, u} C`. -/
def FrameCond.closure (C : Set FrameCond) : Set FrameCond :=
  {c | ∀ F ∈ FrameClass.{w, u} C, F.SatisfiesCond c}

@[simp] theorem FrameCond.mem_closure_iff {C : Set FrameCond} {c : FrameCond} :
    c ∈ FrameCond.closure.{w, u} C ↔ ∀ F ∈ FrameClass.{w, u} C, F.SatisfiesCond c := by
  conv_lhs => unfold FrameCond.closure
  rfl

/-- Any frame condition set `C` is a subset of its consequence closure. -/
theorem FrameCond.subset_closure (C : Set FrameCond) : C ⊆ FrameCond.closure.{w, u} C :=
  fun _ hc _ hF ↦ (mem_frameClass_iff.mp hF) _ hc

/-- Consequence closure of `C` determines the same frame class as `C`. -/
theorem frameClass_closure_eq (C : Set FrameCond) :
    FrameClass.{w, u} (FrameCond.closure.{w, u} C) = FrameClass.{w, u} C := by
  ext F
  simp only [mem_frameClass_iff, FrameCond.mem_closure_iff]
  exact ⟨fun h c hc ↦ h c (fun _ hF ↦ hF c hc), fun h c hc ↦ hc F h⟩

/-- Classical domains entail increasing inner domains. -/
theorem Frame.IsClassical.isIncreasing {F : Frame.{w, u}} (h : F.IsClassical) :
    F.IsIncreasing :=
  fun _ x _ ↦ by rw [h _]; exact Set.mem_univ x

/-- Classical domains entail decreasing inner domains. -/
theorem Frame.IsClassical.isDecreasing {F : Frame.{w, u}} (h : F.IsClassical) :
    F.IsDecreasing :=
  fun _ x _ ↦ by rw [h _]; exact Set.mem_univ x

/-- Classical domains entail non-empty inner domains. -/
theorem Frame.IsClassical.isNonEmpty {F : Frame.{w, u}} (h : F.IsClassical) :
    F.IsNonEmpty :=
  fun w ↦ by
    obtain ⟨o⟩ := F.u_nonempty
    exact ⟨o, by rw [h w]; exact Set.mem_univ o⟩

end

end FrameAndConditions

section FormulaEval

variable {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

public section

/-- Evaluate a free term `t` in model `M` at world `w` under assignment `σ`. -/
def Model.evalTerm (M : Model.{w, u} Con Rel) (w : M.W) (σ : Var → M.U) :
    Term Var Con → M.U
  | .fvar x => σ x
  | .con a => M.constInterp w a

@[simp] theorem Model.evalTerm_fvar (M : Model.{w, u} Con Rel) (w : M.W) (σ : Var → M.U)
    (x : Var) : M.evalTerm w σ (.fvar x) = σ x := by
  conv_lhs => unfold Model.evalTerm

@[simp] theorem Model.evalTerm_con (M : Model.{w, u} Con Rel) (w : M.W) (σ : Var → M.U)
    (a : Con) : M.evalTerm w σ (.con a) = M.constInterp w a := by
  conv_lhs => unfold Model.evalTerm

/-- Term evaluation is invariant along accessibility edges. -/
theorem Model.evalTerm_eq_of_rel (M : Model.{w, u} Con Rel) {w v : M.W} (hwv : (w, v) ∈ M.R)
    (σ : Var → M.U) (t : Term Var Con) : M.evalTerm w σ t = M.evalTerm v σ t := by
  cases t with
  | fvar _ => rfl
  | con a => exact M.constInterp_rigid a hwv

/-- Term evaluation is invariant across undirected accessibility paths. -/
theorem Model.evalTerm_eq_of_eqvGen (M : Model.{w, u} Con Rel) {w v : M.W}
    (hwv : Relation.EqvGen (fun a b : M.W ↦ (a, b) ∈ M.R) w v)
    (σ : Var → M.U) (t : Term Var Con) : M.evalTerm w σ t = M.evalTerm v σ t := by
  induction hwv with
  | rel _ _ h => exact M.evalTerm_eq_of_rel h σ t
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Evaluate a `ScopedTerm` at world `w` under bound stack `env : Fin n → M.U` and
free assignment `σ : Var → M.U`. -/
def Model.evalScopedTerm (M : Model.{w, u} Con Rel) (w : M.W) {n : ℕ}
    (env : Fin n → M.U) (σ : Var → M.U) : ScopedTerm Var Con n → M.U
  | .inl i => env i
  | .inr t => M.evalTerm w σ t

@[simp] theorem Model.evalScopedTerm_inl (M : Model.{w, u} Con Rel) (w : M.W) {n : ℕ}
    (env : Fin n → M.U) (σ : Var → M.U) (i : Fin n) :
    M.evalScopedTerm w env σ (.inl i) = env i := by
  conv_lhs => unfold Model.evalScopedTerm

@[simp] theorem Model.evalScopedTerm_inr (M : Model.{w, u} Con Rel) (w : M.W) {n : ℕ}
    (env : Fin n → M.U) (σ : Var → M.U) (t : Term Var Con) :
    M.evalScopedTerm w env σ (.inr t) = M.evalTerm w σ t := by
  conv_lhs => unfold Model.evalScopedTerm

/-- Auxiliary Kripke satisfaction `M, w, env, σ ⊩ φ` for `n`-scoped NNF formulas. -/
def Model.SatisfiesAux (M : Model.{w, u} Con Rel) :
    {n : ℕ} → M.W → (Fin n → M.U) → (Var → M.U) → Formula Var Con Rel n → Prop
  | _, w, env, σ, .pred P ts => (fun i ↦ M.evalScopedTerm w env σ (ts i)) ∈ M.predInterp w P
  | _, w, env, σ, .npred P ts => (fun i ↦ M.evalScopedTerm w env σ (ts i)) ∉ M.predInterp w P
  | _, w, env, σ, .eq t s => M.evalScopedTerm w env σ t = M.evalScopedTerm w env σ s
  | _, w, env, σ, .neq t s => M.evalScopedTerm w env σ t ≠ M.evalScopedTerm w env σ s
  | _, w, env, σ, .or φ ψ => M.SatisfiesAux w env σ φ ∨ M.SatisfiesAux w env σ ψ
  | _, w, env, σ, .and φ ψ => M.SatisfiesAux w env σ φ ∧ M.SatisfiesAux w env σ ψ
  | _, w, env, σ, .ex φ => ∃ o ∈ M.D w, M.SatisfiesAux w (Fin.cons o env) σ φ
  | _, w, env, σ, .all φ => ∀ o ∈ M.D w, M.SatisfiesAux w (Fin.cons o env) σ φ
  | _, w, env, σ, .dia φ => ∃ u : M.W, (w, u) ∈ M.R ∧ M.SatisfiesAux u env σ φ
  | _, w, env, σ, .box φ => ∀ u : M.W, (w, u) ∈ M.R → M.SatisfiesAux u env σ φ

/-- Satisfaction relation `M, w, σ ⊩ φ` (`body-prelims2.tex:82-108`). -/
def Model.Satisfies (M : Model.{w, u} Con Rel) (w : M.W) (σ : Var → M.U)
    (φ : Formula Var Con Rel 0) : Prop :=
  M.SatisfiesAux w Fin.elim0 σ φ

@[simp] theorem Model.satisfiesAux_pred (M : Model.{w, u} Con Rel) (w : M.W) {n m : ℕ}
    (env : Fin n → M.U) (σ : Var → M.U) (P : Rel m) (ts : Fin m → ScopedTerm Var Con n) :
    M.SatisfiesAux w env σ (.pred P ts) ↔
      (fun i ↦ M.evalScopedTerm w env σ (ts i)) ∈ M.predInterp w P := by
  conv_lhs => unfold Model.SatisfiesAux

@[simp] theorem Model.satisfiesAux_npred (M : Model.{w, u} Con Rel) (w : M.W) {n m : ℕ}
    (env : Fin n → M.U) (σ : Var → M.U) (P : Rel m) (ts : Fin m → ScopedTerm Var Con n) :
    M.SatisfiesAux w env σ (.npred P ts) ↔
      (fun i ↦ M.evalScopedTerm w env σ (ts i)) ∉ M.predInterp w P := by
  conv_lhs => unfold Model.SatisfiesAux

@[simp] theorem Model.satisfiesAux_eq (M : Model.{w, u} Con Rel) (w : M.W) {n : ℕ}
    (env : Fin n → M.U) (σ : Var → M.U) (t s : ScopedTerm Var Con n) :
    M.SatisfiesAux w env σ (.eq t s) ↔
      M.evalScopedTerm w env σ t = M.evalScopedTerm w env σ s := by
  conv_lhs => unfold Model.SatisfiesAux

@[simp] theorem Model.satisfiesAux_neq (M : Model.{w, u} Con Rel) (w : M.W) {n : ℕ}
    (env : Fin n → M.U) (σ : Var → M.U) (t s : ScopedTerm Var Con n) :
    M.SatisfiesAux w env σ (.neq t s) ↔
      M.evalScopedTerm w env σ t ≠ M.evalScopedTerm w env σ s := by
  conv_lhs => unfold Model.SatisfiesAux

@[simp] theorem Model.satisfiesAux_or (M : Model.{w, u} Con Rel) (w : M.W) {n : ℕ}
    (env : Fin n → M.U) (σ : Var → M.U) (φ ψ : Formula Var Con Rel n) :
    M.SatisfiesAux w env σ (.or φ ψ) ↔
      M.SatisfiesAux w env σ φ ∨ M.SatisfiesAux w env σ ψ := by
  conv_lhs => unfold Model.SatisfiesAux

@[simp] theorem Model.satisfiesAux_and (M : Model.{w, u} Con Rel) (w : M.W) {n : ℕ}
    (env : Fin n → M.U) (σ : Var → M.U) (φ ψ : Formula Var Con Rel n) :
    M.SatisfiesAux w env σ (.and φ ψ) ↔
      M.SatisfiesAux w env σ φ ∧ M.SatisfiesAux w env σ ψ := by
  conv_lhs => unfold Model.SatisfiesAux

@[simp] theorem Model.satisfiesAux_ex (M : Model.{w, u} Con Rel) (w : M.W) {n : ℕ}
    (env : Fin n → M.U) (σ : Var → M.U) (φ : Formula Var Con Rel (n + 1)) :
    M.SatisfiesAux w env σ (.ex φ) ↔
      ∃ o ∈ M.D w, M.SatisfiesAux w (Fin.cons o env) σ φ := by
  conv_lhs => unfold Model.SatisfiesAux

@[simp] theorem Model.satisfiesAux_all (M : Model.{w, u} Con Rel) (w : M.W) {n : ℕ}
    (env : Fin n → M.U) (σ : Var → M.U) (φ : Formula Var Con Rel (n + 1)) :
    M.SatisfiesAux w env σ (.all φ) ↔
      ∀ o ∈ M.D w, M.SatisfiesAux w (Fin.cons o env) σ φ := by
  conv_lhs => unfold Model.SatisfiesAux

@[simp] theorem Model.satisfiesAux_dia (M : Model.{w, u} Con Rel) (w : M.W) {n : ℕ}
    (env : Fin n → M.U) (σ : Var → M.U) (φ : Formula Var Con Rel n) :
    M.SatisfiesAux w env σ (.dia φ) ↔
      ∃ u : M.W, (w, u) ∈ M.R ∧ M.SatisfiesAux u env σ φ := by
  conv_lhs => unfold Model.SatisfiesAux

@[simp] theorem Model.satisfiesAux_box (M : Model.{w, u} Con Rel) (w : M.W) {n : ℕ}
    (env : Fin n → M.U) (σ : Var → M.U) (φ : Formula Var Con Rel n) :
    M.SatisfiesAux w env σ (.box φ) ↔
      ∀ u : M.W, (w, u) ∈ M.R → M.SatisfiesAux u env σ φ := by
  conv_lhs => unfold Model.SatisfiesAux

/-- Definitional expansion of `Model.Satisfies`. -/
theorem Model.satisfies_def (M : Model.{w, u} Con Rel) (w : M.W) (σ : Var → M.U)
    (φ : Formula Var Con Rel 0) : M.Satisfies w σ φ = M.SatisfiesAux w Fin.elim0 σ φ := by
  conv_lhs => unfold Model.Satisfies

@[simp] theorem Model.satisfiesAux_neg (M : Model.{w, u} Con Rel) :
    {n : ℕ} → (w : M.W) → (env : Fin n → M.U) → (σ : Var → M.U) →
    (φ : Formula Var Con Rel n) → (M.SatisfiesAux w env σ φ.neg ↔ ¬ M.SatisfiesAux w env σ φ)
  | _, _, _, _, .pred _ _ => by simp
  | _, _, _, _, .npred _ _ => by simp [not_not]
  | _, _, _, _, .eq _ _ => by simp
  | _, _, _, _, .neq _ _ => by simp [not_not]
  | _, w, env, σ, .or φ ψ => by
    simp [M.satisfiesAux_neg w env σ φ, M.satisfiesAux_neg w env σ ψ, not_or]
  | _, w, env, σ, .and φ ψ => by
    simp [M.satisfiesAux_neg w env σ φ, M.satisfiesAux_neg w env σ ψ]
    tauto
  | _, w, env, σ, .ex φ => by simp [M.satisfiesAux_neg w _ σ φ]
  | _, w, env, σ, .all φ => by simp [M.satisfiesAux_neg w _ σ φ]
  | _, w, env, σ, .dia φ => by simp [fun u ↦ M.satisfiesAux_neg u env σ φ]
  | _, w, env, σ, .box φ => by simp [fun u ↦ M.satisfiesAux_neg u env σ φ]

@[simp] theorem Model.satisfies_neg (M : Model.{w, u} Con Rel) (w : M.W) (σ : Var → M.U)
    (φ : Formula Var Con Rel 0) :
    M.Satisfies w σ φ.neg ↔ ¬ M.Satisfies w σ φ := by
  rw [Model.satisfies_def, Model.satisfies_def]
  exact M.satisfiesAux_neg w Fin.elim0 σ φ

@[simp] theorem Model.not_satisfiesAux_bot (M : Model.{w, u} Con Rel) (w : M.W) {n : ℕ}
    (env : Fin n → M.U) (σ : Var → M.U) :
    ¬ M.SatisfiesAux w env σ Formula.bot := by
  simp [Formula.bot_def]

@[simp] theorem Model.satisfiesAux_top (M : Model.{w, u} Con Rel) (w : M.W) {n : ℕ}
    (env : Fin n → M.U) (σ : Var → M.U) :
    M.SatisfiesAux w env σ Formula.top := by
  simp [Formula.top_def]

@[simp] theorem Model.not_satisfies_bot (M : Model.{w, u} Con Rel) (w : M.W) (σ : Var → M.U) :
    ¬ M.Satisfies w σ Formula.bot := by
  rw [Model.satisfies_def]
  exact M.not_satisfiesAux_bot w Fin.elim0 σ

@[simp] theorem Model.satisfies_top (M : Model.{w, u} Con Rel) (w : M.W) (σ : Var → M.U) :
    M.Satisfies w σ Formula.top := by
  rw [Model.satisfies_def]
  exact M.satisfiesAux_top w Fin.elim0 σ

@[simp] theorem Model.satisfiesAux_imp (M : Model.{w, u} Con Rel) (w : M.W) {n : ℕ}
    (env : Fin n → M.U) (σ : Var → M.U) (φ ψ : Formula Var Con Rel n) :
    M.SatisfiesAux w env σ (φ.imp ψ) ↔
      (M.SatisfiesAux w env σ φ → M.SatisfiesAux w env σ ψ) := by
  rw [Formula.imp_def, satisfiesAux_or, satisfiesAux_neg, imp_iff_not_or]

@[simp] theorem Model.satisfies_imp (M : Model.{w, u} Con Rel) (w : M.W) (σ : Var → M.U)
    (φ ψ : Formula Var Con Rel 0) :
    M.Satisfies w σ (φ.imp ψ) ↔ (M.Satisfies w σ φ → M.Satisfies w σ ψ) := by
  rw [Model.satisfies_def, Model.satisfies_def, Model.satisfies_def]
  exact M.satisfiesAux_imp w Fin.elim0 σ φ ψ

/-- Semantic characterization of a propositional valuation induced by `M, w, σ`. -/
theorem Model.evalPropVal_satisfies_iff (M : Model.{w, u} Con Rel) (w : M.W)
    (σ : Var → M.U) :
    (φ : Formula Var Con Rel 0) → (φ.evalPropVal (M.Satisfies w σ) ↔ M.Satisfies w σ φ)
  | .pred _ _ => by simp
  | .npred _ _ => by
    rw [Formula.evalPropVal_npred, ← Model.satisfies_neg]
    simp [Model.satisfies_def]
  | .eq _ _ => by simp
  | .neq _ _ => by
    rw [Formula.evalPropVal_neq, ← Model.satisfies_neg]
    simp [Model.satisfies_def]
  | .or φ ψ => by
    rw [Formula.evalPropVal_or, M.evalPropVal_satisfies_iff w σ φ,
      M.evalPropVal_satisfies_iff w σ ψ, Model.satisfies_def, Model.satisfies_def,
      Model.satisfies_def, Model.satisfiesAux_or]
  | .and φ ψ => by
    rw [Formula.evalPropVal_and, M.evalPropVal_satisfies_iff w σ φ,
      M.evalPropVal_satisfies_iff w σ ψ, Model.satisfies_def, Model.satisfies_def,
      Model.satisfies_def, Model.satisfiesAux_and]
  | .ex _ => by simp
  | .all φ => by
    rw [Formula.evalPropVal_all, ← Model.satisfies_neg]
    simp [Model.satisfies_def]
  | .dia _ => by simp
  | .box φ => by
    rw [Formula.evalPropVal_box, ← Model.satisfies_neg]
    simp [Model.satisfies_def]

/-- Every classical propositional tautology holds at every world of every model. -/
theorem Model.satisfies_of_isPropTaut (M : Model.{w, u} Con Rel) (w : M.W)
    (σ : Var → M.U) {φ : Formula Var Con Rel 0} (h : φ.IsPropTaut) :
    M.Satisfies w σ φ :=
  (M.evalPropVal_satisfies_iff w σ φ).mp ((Formula.isPropTaut_iff φ).mp h (M.Satisfies w σ))

/-- Remark (`body-prelims2.tex:114-115`): `M, w, σ ⊩ E t ↔ evalTerm M w σ t ∈ D_w`. -/
@[simp] theorem Model.satisfies_existsPred_iff (M : Model.{w, u} Con Rel) (w : M.W)
    (σ : Var → M.U) (t : Term Var Con) :
    M.Satisfies w σ (Formula.existsPred t) ↔ M.evalTerm w σ t ∈ M.D w := by
  simp only [satisfies_def, Formula.existsPred_def, satisfiesAux_ex, satisfiesAux_eq,
    evalScopedTerm_inl, Fin.cons_zero, evalScopedTerm_inr]
  exact ⟨fun ⟨o, ho, heo⟩ ↦ heo ▸ ho, fun ht ↦ ⟨M.evalTerm w σ t, ht, rfl⟩⟩

theorem Model.evalScopedTerm_openAt (M : Model.{w, u} Con Rel) (w : M.W) {n : ℕ}
    (k : Fin (n + 1)) (s : Term Var Con) (env : Fin n → M.U) (σ : Var → M.U)
    (u : ScopedTerm Var Con (n + 1)) :
    M.evalScopedTerm w env σ (ScopedTerm.openAt k s u) =
      M.evalScopedTerm w (k.insertNth (M.evalTerm w σ s) env) σ u := by
  cases u with
  | inl i =>
    by_cases hik : i = k
    · subst hik; simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      simp
  | inr t => simp

private theorem insertNth_succ_cons {α : Type*} {n : ℕ} (k : Fin (n + 1)) (v o : α)
    (env : Fin n → α) :
    (Fin.cons (α := fun _ ↦ α) o (k.insertNth (α := fun _ ↦ α) v env)) =
      k.succ.insertNth (α := fun _ ↦ α) v (Fin.cons (α := fun _ ↦ α) o env) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j; simp

theorem Model.satisfiesAux_openAt (M : Model.{w, u} Con Rel) :
    {n : ℕ} → (k : Fin (n + 1)) → (s : Term Var Con) → (w : M.W) →
    (env : Fin n → M.U) → (σ : Var → M.U) → (φ : Formula Var Con Rel (n + 1)) →
    (M.SatisfiesAux w env σ (φ.openAt k s) ↔
      M.SatisfiesAux w (k.insertNth (M.evalTerm w σ s) env) σ φ)
  | _, k, s, w, env, σ, .pred P ts => by
    simp [Formula.openAt_pred, evalScopedTerm_openAt]
  | _, k, s, w, env, σ, .npred P ts => by
    simp [Formula.openAt_npred, evalScopedTerm_openAt]
  | _, k, s, w, env, σ, .eq t₁ t₂ => by
    simp [Formula.openAt_eq, evalScopedTerm_openAt]
  | _, k, s, w, env, σ, .neq t₁ t₂ => by
    simp [Formula.openAt_neq, evalScopedTerm_openAt]
  | _, k, s, w, env, σ, .or φ ψ => by
    simp [Formula.openAt_or, M.satisfiesAux_openAt k s w env σ φ,
      M.satisfiesAux_openAt k s w env σ ψ]
  | _, k, s, w, env, σ, .and φ ψ => by
    simp [Formula.openAt_and, M.satisfiesAux_openAt k s w env σ φ,
      M.satisfiesAux_openAt k s w env σ ψ]
  | _, k, s, w, env, σ, .ex φ => by
    simp only [Formula.openAt_ex, satisfiesAux_ex]
    refine exists_congr fun o ↦ and_congr_right fun _ ↦ ?_
    rw [M.satisfiesAux_openAt k.succ s w (Fin.cons o env) σ φ, insertNth_succ_cons]
  | _, k, s, w, env, σ, .all φ => by
    simp only [Formula.openAt_all, satisfiesAux_all]
    refine forall₂_congr fun o _ ↦ ?_
    rw [M.satisfiesAux_openAt k.succ s w (Fin.cons o env) σ φ, insertNth_succ_cons]
  | _, k, s, w, env, σ, .dia φ => by
    simp only [Formula.openAt_dia, satisfiesAux_dia]
    refine exists_congr fun u ↦ and_congr_right fun hwu ↦ ?_
    rw [M.satisfiesAux_openAt k s u env σ φ, M.evalTerm_eq_of_rel hwu σ s]
  | _, k, s, w, env, σ, .box φ => by
    simp only [Formula.openAt_box, satisfiesAux_box]
    refine forall₂_congr fun u hwu ↦ ?_
    rw [M.satisfiesAux_openAt k s u env σ φ, M.evalTerm_eq_of_rel hwu σ s]

theorem Model.satisfies_open0 (M : Model.{w, u} Con Rel) (s : Term Var Con) (w : M.W)
    (σ : Var → M.U) (φ : Formula Var Con Rel 1) :
    M.Satisfies w σ (φ.open0 s) ↔
      M.SatisfiesAux w (Fin.cons (M.evalTerm w σ s) Fin.elim0) σ φ := by
  have h := M.satisfiesAux_openAt 0 s w Fin.elim0 σ φ
  simpa [satisfies_def] using h

theorem Model.evalTerm_subst (M : Model.{w, u} Con Rel) (w : M.W) (σ : Var → M.U)
    (x : Var) (s t : Term Var Con) :
    M.evalTerm w σ (t.subst x s) =
      M.evalTerm w (by classical exact Function.update σ x (M.evalTerm w σ s)) t := by
  classical
  cases t with
  | fvar y =>
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy, Function.update_of_ne]
  | con a => simp

theorem Model.evalScopedTerm_subst (M : Model.{w, u} Con Rel) (w : M.W) {n : ℕ}
    (env : Fin n → M.U) (σ : Var → M.U) (x : Var) (s : Term Var Con)
    (u : ScopedTerm Var Con n) :
    M.evalScopedTerm w env σ (ScopedTerm.subst x s u) =
      M.evalScopedTerm w env
        (by classical exact Function.update σ x (M.evalTerm w σ s)) u := by
  cases u with
  | inl i => simp
  | inr t => simp [M.evalTerm_subst w σ x s t]

theorem Model.satisfiesAux_subst (M : Model.{w, u} Con Rel) (x : Var) (s : Term Var Con) :
    {n : ℕ} → (w : M.W) → (env : Fin n → M.U) → (σ : Var → M.U) →
    (φ : Formula Var Con Rel n) →
    (M.SatisfiesAux w env σ (φ.subst x s) ↔
      M.SatisfiesAux w env (by classical exact Function.update σ x (M.evalTerm w σ s)) φ)
  | _, w, env, σ, .pred P ts => by
    simp [Formula.subst_pred, evalScopedTerm_subst]
  | _, w, env, σ, .npred P ts => by
    simp [Formula.subst_npred, evalScopedTerm_subst]
  | _, w, env, σ, .eq t₁ t₂ => by
    simp [Formula.subst_eq, evalScopedTerm_subst]
  | _, w, env, σ, .neq t₁ t₂ => by
    simp [Formula.subst_neq, evalScopedTerm_subst]
  | _, w, env, σ, .or φ ψ => by
    simp [Formula.subst_or, M.satisfiesAux_subst x s w env σ φ,
      M.satisfiesAux_subst x s w env σ ψ]
  | _, w, env, σ, .and φ ψ => by
    simp [Formula.subst_and, M.satisfiesAux_subst x s w env σ φ,
      M.satisfiesAux_subst x s w env σ ψ]
  | _, w, env, σ, .ex φ => by
    simp only [Formula.subst_ex, satisfiesAux_ex]
    exact exists_congr fun o ↦ and_congr_right fun _ ↦
      M.satisfiesAux_subst x s w (Fin.cons o env) σ φ
  | _, w, env, σ, .all φ => by
    simp only [Formula.subst_all, satisfiesAux_all]
    exact forall₂_congr fun o _ ↦
      M.satisfiesAux_subst x s w (Fin.cons o env) σ φ
  | _, w, env, σ, .dia φ => by
    simp only [Formula.subst_dia, satisfiesAux_dia]
    refine exists_congr fun u ↦ and_congr_right fun hwu ↦ ?_
    rw [M.satisfiesAux_subst x s u env σ φ, M.evalTerm_eq_of_rel hwu σ s]
  | _, w, env, σ, .box φ => by
    simp only [Formula.subst_box, satisfiesAux_box]
    refine forall₂_congr fun u hwu ↦ ?_
    rw [M.satisfiesAux_subst x s u env σ φ, M.evalTerm_eq_of_rel hwu σ s]

theorem Model.satisfies_subst (M : Model.{w, u} Con Rel) (x : Var) (s : Term Var Con)
    (w : M.W) (σ : Var → M.U) (φ : Formula Var Con Rel 0) :
    M.Satisfies w σ (φ.subst x s) ↔
      M.Satisfies w (by classical exact Function.update σ x (M.evalTerm w σ s)) φ := by
  rw [Model.satisfies_def, Model.satisfies_def]
  exact M.satisfiesAux_subst x s w Fin.elim0 σ φ

theorem Model.evalTerm_congr_of_notMem (M : Model.{w, u} Con Rel) (w : M.W)
    {σ τ : Var → M.U} (t : Term Var Con) (h : ∀ x ∈ t.freeVars, σ x = τ x) :
    M.evalTerm w σ t = M.evalTerm w τ t := by
  cases t with
  | fvar y => exact h y (by simp)
  | con _ => rfl

theorem Model.satisfiesAux_congr_of_notMem (M : Model.{w, u} Con Rel) :
    {n : ℕ} → (w : M.W) → (env : Fin n → M.U) → {σ τ : Var → M.U} →
    (φ : Formula Var Con Rel n) → (∀ x ∈ φ.freeVars, σ x = τ x) →
    (M.SatisfiesAux w env σ φ ↔ M.SatisfiesAux w env τ φ)
  | _, w, env, σ, τ, .pred P ts, h => by
    have hts : ∀ i, M.evalScopedTerm w env σ (ts i) = M.evalScopedTerm w env τ (ts i) := by
      intro i
      cases hts : ts i with
      | inl _ => rfl
      | inr t =>
        exact M.evalTerm_congr_of_notMem w t fun x hx ↦
          h x (by simp only [Formula.freeVars_pred, Set.mem_iUnion]; exact ⟨i, by simp [hts, hx]⟩)
    simp [hts]
  | _, w, env, σ, τ, .npred P ts, h => by
    have hts : ∀ i, M.evalScopedTerm w env σ (ts i) = M.evalScopedTerm w env τ (ts i) := by
      intro i
      cases hts : ts i with
      | inl _ => rfl
      | inr t =>
        exact M.evalTerm_congr_of_notMem w t fun x hx ↦
          h x (by simp only [Formula.freeVars_npred, Set.mem_iUnion]; exact ⟨i, by simp [hts, hx]⟩)
    simp [hts]
  | _, w, env, σ, τ, .eq t₁ t₂, h => by
    have h₁ : M.evalScopedTerm w env σ t₁ = M.evalScopedTerm w env τ t₁ := by
      cases t₁ with
      | inl _ => rfl
      | inr t => exact M.evalTerm_congr_of_notMem w t fun x hx ↦ h x (by simp [hx])
    have h₂ : M.evalScopedTerm w env σ t₂ = M.evalScopedTerm w env τ t₂ := by
      cases t₂ with
      | inl _ => rfl
      | inr t => exact M.evalTerm_congr_of_notMem w t fun x hx ↦ h x (by simp [hx])
    simp [h₁, h₂]
  | _, w, env, σ, τ, .neq t₁ t₂, h => by
    have h₁ : M.evalScopedTerm w env σ t₁ = M.evalScopedTerm w env τ t₁ := by
      cases t₁ with
      | inl _ => rfl
      | inr t => exact M.evalTerm_congr_of_notMem w t fun x hx ↦ h x (by simp [hx])
    have h₂ : M.evalScopedTerm w env σ t₂ = M.evalScopedTerm w env τ t₂ := by
      cases t₂ with
      | inl _ => rfl
      | inr t => exact M.evalTerm_congr_of_notMem w t fun x hx ↦ h x (by simp [hx])
    simp [h₁, h₂]
  | _, w, env, σ, τ, .or φ ψ, h => by
    simp [M.satisfiesAux_congr_of_notMem w env φ fun x hx ↦ h x (by simp [hx]),
      M.satisfiesAux_congr_of_notMem w env ψ fun x hx ↦ h x (by simp [hx])]
  | _, w, env, σ, τ, .and φ ψ, h => by
    simp [M.satisfiesAux_congr_of_notMem w env φ fun x hx ↦ h x (by simp [hx]),
      M.satisfiesAux_congr_of_notMem w env ψ fun x hx ↦ h x (by simp [hx])]
  | _, w, env, σ, τ, .ex φ, h => by
    simp only [satisfiesAux_ex]
    exact exists_congr fun o ↦ and_congr_right fun _ ↦
      M.satisfiesAux_congr_of_notMem w (Fin.cons o env) φ (by simpa using h)
  | _, w, env, σ, τ, .all φ, h => by
    simp only [satisfiesAux_all]
    exact forall₂_congr fun o _ ↦
      M.satisfiesAux_congr_of_notMem w (Fin.cons o env) φ (by simpa using h)
  | _, w, env, σ, τ, .dia φ, h => by
    simp only [satisfiesAux_dia]
    exact exists_congr fun u ↦ and_congr_right fun _ ↦
      M.satisfiesAux_congr_of_notMem u env φ (by simpa using h)
  | _, w, env, σ, τ, .box φ, h => by
    simp only [satisfiesAux_box]
    exact forall₂_congr fun u _ ↦
      M.satisfiesAux_congr_of_notMem u env φ (by simpa using h)

theorem Model.satisfies_congr_of_notMem (M : Model.{w, u} Con Rel) (w : M.W)
    {σ τ : Var → M.U} (φ : Formula Var Con Rel 0) (h : ∀ x ∈ φ.freeVars, σ x = τ x) :
    M.Satisfies w σ φ ↔ M.Satisfies w τ φ := by
  rw [Model.satisfies_def, Model.satisfies_def]
  exact M.satisfiesAux_congr_of_notMem w Fin.elim0 φ h

theorem Model.satisfiesAux_weakenAt (M : Model.{w, u} Con Rel) :
    {n : ℕ} → (k : Fin (n + 1)) → (v : M.U) → (w : M.W) →
    (env : Fin n → M.U) → (σ : Var → M.U) → (φ : Formula Var Con Rel n) →
    (M.SatisfiesAux w (k.insertNth v env) σ (φ.weakenAt k) ↔ M.SatisfiesAux w env σ φ)
  | _, k, v, w, env, σ, .pred P ts => by
    have hts : ∀ i, M.evalScopedTerm w (k.insertNth v env) σ (ScopedTerm.weakenAt k (ts i)) =
        M.evalScopedTerm w env σ (ts i) := by
      intro i; cases h : ts i <;> simp
    simp [hts]
  | _, k, v, w, env, σ, .npred P ts => by
    have hts : ∀ i, M.evalScopedTerm w (k.insertNth v env) σ (ScopedTerm.weakenAt k (ts i)) =
        M.evalScopedTerm w env σ (ts i) := by
      intro i; cases h : ts i <;> simp
    simp [hts]
  | _, k, v, w, env, σ, .eq t₁ t₂ => by
    have h₁ : M.evalScopedTerm w (k.insertNth v env) σ (ScopedTerm.weakenAt k t₁) =
        M.evalScopedTerm w env σ t₁ := by cases t₁ <;> simp
    have h₂ : M.evalScopedTerm w (k.insertNth v env) σ (ScopedTerm.weakenAt k t₂) =
        M.evalScopedTerm w env σ t₂ := by cases t₂ <;> simp
    simp [h₁, h₂]
  | _, k, v, w, env, σ, .neq t₁ t₂ => by
    have h₁ : M.evalScopedTerm w (k.insertNth v env) σ (ScopedTerm.weakenAt k t₁) =
        M.evalScopedTerm w env σ t₁ := by cases t₁ <;> simp
    have h₂ : M.evalScopedTerm w (k.insertNth v env) σ (ScopedTerm.weakenAt k t₂) =
        M.evalScopedTerm w env σ t₂ := by cases t₂ <;> simp
    simp [h₁, h₂]
  | _, k, v, w, env, σ, .or φ ψ => by
    simp [M.satisfiesAux_weakenAt k v w env σ φ,
      M.satisfiesAux_weakenAt k v w env σ ψ]
  | _, k, v, w, env, σ, .and φ ψ => by
    simp [M.satisfiesAux_weakenAt k v w env σ φ,
      M.satisfiesAux_weakenAt k v w env σ ψ]
  | _, k, v, w, env, σ, .ex φ => by
    simp only [Formula.weakenAt_ex, satisfiesAux_ex]
    refine exists_congr fun o ↦ and_congr_right fun _ ↦ ?_
    rw [insertNth_succ_cons]
    exact M.satisfiesAux_weakenAt k.succ v w (Fin.cons o env) σ φ
  | _, k, v, w, env, σ, .all φ => by
    simp only [Formula.weakenAt_all, satisfiesAux_all]
    refine forall₂_congr fun o _ ↦ ?_
    rw [insertNth_succ_cons]
    exact M.satisfiesAux_weakenAt k.succ v w (Fin.cons o env) σ φ
  | _, k, v, w, env, σ, .dia φ => by
    simp only [Formula.weakenAt_dia, satisfiesAux_dia]
    exact exists_congr fun u ↦ and_congr_right fun _ ↦
      M.satisfiesAux_weakenAt k v u env σ φ
  | _, k, v, w, env, σ, .box φ => by
    simp only [Formula.weakenAt_box, satisfiesAux_box]
    exact forall₂_congr fun u _ ↦
      M.satisfiesAux_weakenAt k v u env σ φ

theorem Model.satisfiesAux_mapBVar (M : Model.{w, u} Con Rel) :
    {m : ℕ} → (f : Fin m → Fin m) → (w : M.W) → (env : Fin m → M.U) → (σ : Var → M.U) →
    (φ : Formula Var Con Rel m) →
    (M.SatisfiesAux w env σ (φ.mapBVar f) ↔ M.SatisfiesAux w (env ∘ f) σ φ)
  | _, f, w, env, σ, .pred P ts => by
    have hts : ∀ i, M.evalScopedTerm w env σ (ScopedTerm.mapBVar f (ts i)) =
        M.evalScopedTerm w (env ∘ f) σ (ts i) := by
      intro i; cases h : ts i <;> simp
    simp [hts]
  | _, f, w, env, σ, .npred P ts => by
    have hts : ∀ i, M.evalScopedTerm w env σ (ScopedTerm.mapBVar f (ts i)) =
        M.evalScopedTerm w (env ∘ f) σ (ts i) := by
      intro i; cases h : ts i <;> simp
    simp [hts]
  | _, f, w, env, σ, .eq t₁ t₂ => by
    have h₁ : M.evalScopedTerm w env σ (ScopedTerm.mapBVar f t₁) =
        M.evalScopedTerm w (env ∘ f) σ t₁ := by cases t₁ <;> simp
    have h₂ : M.evalScopedTerm w env σ (ScopedTerm.mapBVar f t₂) =
        M.evalScopedTerm w (env ∘ f) σ t₂ := by cases t₂ <;> simp
    simp [h₁, h₂]
  | _, f, w, env, σ, .neq t₁ t₂ => by
    have h₁ : M.evalScopedTerm w env σ (ScopedTerm.mapBVar f t₁) =
        M.evalScopedTerm w (env ∘ f) σ t₁ := by cases t₁ <;> simp
    have h₂ : M.evalScopedTerm w env σ (ScopedTerm.mapBVar f t₂) =
        M.evalScopedTerm w (env ∘ f) σ t₂ := by cases t₂ <;> simp
    simp [h₁, h₂]
  | _, f, w, env, σ, .or φ ψ => by
    simp [M.satisfiesAux_mapBVar f w env σ φ, M.satisfiesAux_mapBVar f w env σ ψ]
  | _, f, w, env, σ, .and φ ψ => by
    simp [M.satisfiesAux_mapBVar f w env σ φ, M.satisfiesAux_mapBVar f w env σ ψ]
  | _, f, w, env, σ, .ex φ => by
    simp only [Formula.mapBVar_ex, satisfiesAux_ex]
    refine exists_congr fun o ↦ and_congr_right fun _ ↦ ?_
    rw [M.satisfiesAux_mapBVar _ w (Fin.cons o env) σ φ]
    have hcomp : Fin.cons (α := fun _ ↦ M.U) o env ∘ Fin.cases 0 (fun j ↦ (f j).succ) =
        Fin.cons o (env ∘ f) := by
      ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    rw [hcomp]
  | _, f, w, env, σ, .all φ => by
    simp only [Formula.mapBVar_all, satisfiesAux_all]
    refine forall₂_congr fun o _ ↦ ?_
    rw [M.satisfiesAux_mapBVar _ w (Fin.cons o env) σ φ]
    have hcomp : Fin.cons (α := fun _ ↦ M.U) o env ∘ Fin.cases 0 (fun j ↦ (f j).succ) =
        Fin.cons o (env ∘ f) := by
      ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    rw [hcomp]
  | _, f, w, env, σ, .dia φ => by
    simp only [Formula.mapBVar_dia, satisfiesAux_dia]
    exact exists_congr fun u ↦ and_congr_right fun _ ↦ M.satisfiesAux_mapBVar f u env σ φ
  | _, f, w, env, σ, .box φ => by
    simp only [Formula.mapBVar_box, satisfiesAux_box]
    exact forall₂_congr fun u _ ↦ M.satisfiesAux_mapBVar f u env σ φ

theorem Model.satisfiesAux_swap01 (M : Model.{w, u} Con Rel) {n : ℕ} (w : M.W)
    (a b : M.U) (env : Fin n → M.U) (σ : Var → M.U) (φ : Formula Var Con Rel (n + 2)) :
    M.SatisfiesAux w (Fin.cons a (Fin.cons b env)) σ φ.swap01 ↔
      M.SatisfiesAux w (Fin.cons b (Fin.cons a env)) σ φ := by
  rw [Formula.swap01_def, Model.satisfiesAux_mapBVar]
  have hcomp : Fin.cons a (Fin.cons b env) ∘ Equiv.swap (0 : Fin (n + 2)) 1 =
      Fin.cons b (Fin.cons a env) := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [Equiv.swap_apply_left]
    · intro j
      refine Fin.cases ?_ ?_ j
      · simp [Equiv.swap_apply_right]
      · intro k
        have h0 : k.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
        have h1 : k.succ.succ ≠ (1 : Fin (n + 2)) := by
          intro h'; exact Fin.succ_ne_zero k (Fin.succ_inj.mp h')
        simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
  rw [hcomp]

theorem Model.satisfiesAux_absAt (M : Model.{w, u} Con Rel) :
    {n : ℕ} → (k : Fin (n + 1)) → (x : Var) → (o : M.U) → (w : M.W) →
    (env : Fin n → M.U) → (σ : Var → M.U) → (φ : Formula Var Con Rel n) →
    (M.SatisfiesAux w (k.insertNth o env) σ (φ.absAt k x) ↔
      M.SatisfiesAux w env (by classical exact Function.update σ x o) φ)
  | _, k, x, o, w, env, σ, .pred P ts => by
    classical
    have hts : ∀ i, M.evalScopedTerm w (k.insertNth o env) σ (ScopedTerm.absAt k x (ts i)) =
        M.evalScopedTerm w env (Function.update σ x o) (ts i) := by
      intro i
      cases h : ts i with
      | inl j => simp
      | inr t =>
        cases t with
        | fvar y =>
          by_cases hy : y = x
          · subst hy; simp
          · simp [hy, Function.update_of_ne]
        | con a => simp
    simp [hts]
  | _, k, x, o, w, env, σ, .npred P ts => by
    classical
    have hts : ∀ i, M.evalScopedTerm w (k.insertNth o env) σ (ScopedTerm.absAt k x (ts i)) =
        M.evalScopedTerm w env (Function.update σ x o) (ts i) := by
      intro i
      cases h : ts i with
      | inl j => simp
      | inr t =>
        cases t with
        | fvar y =>
          by_cases hy : y = x
          · subst hy; simp
          · simp [hy, Function.update_of_ne]
        | con a => simp
    simp [hts]
  | _, k, x, o, w, env, σ, .eq t₁ t₂ => by
    classical
    have hterm : ∀ t : ScopedTerm Var Con _,
        M.evalScopedTerm w (k.insertNth o env) σ (ScopedTerm.absAt k x t) =
          M.evalScopedTerm w env (Function.update σ x o) t := by
      intro t
      cases t with
      | inl j => simp
      | inr t =>
        cases t with
        | fvar y =>
          by_cases hy : y = x
          · subst hy; simp
          · simp [hy, Function.update_of_ne]
        | con a => simp
    simp [hterm t₁, hterm t₂]
  | _, k, x, o, w, env, σ, .neq t₁ t₂ => by
    classical
    have hterm : ∀ t : ScopedTerm Var Con _,
        M.evalScopedTerm w (k.insertNth o env) σ (ScopedTerm.absAt k x t) =
          M.evalScopedTerm w env (Function.update σ x o) t := by
      intro t
      cases t with
      | inl j => simp
      | inr t =>
        cases t with
        | fvar y =>
          by_cases hy : y = x
          · subst hy; simp
          · simp [hy, Function.update_of_ne]
        | con a => simp
    simp [hterm t₁, hterm t₂]
  | _, k, x, o, w, env, σ, .or φ ψ => by
    simp [M.satisfiesAux_absAt k x o w env σ φ,
      M.satisfiesAux_absAt k x o w env σ ψ]
  | _, k, x, o, w, env, σ, .and φ ψ => by
    simp [M.satisfiesAux_absAt k x o w env σ φ,
      M.satisfiesAux_absAt k x o w env σ ψ]
  | _, k, x, o, w, env, σ, .ex φ => by
    simp only [Formula.absAt_ex, satisfiesAux_ex]
    refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
    rw [insertNth_succ_cons]
    exact M.satisfiesAux_absAt k.succ x o w (Fin.cons a env) σ φ
  | _, k, x, o, w, env, σ, .all φ => by
    simp only [Formula.absAt_all, satisfiesAux_all]
    refine forall₂_congr fun a _ ↦ ?_
    rw [insertNth_succ_cons]
    exact M.satisfiesAux_absAt k.succ x o w (Fin.cons a env) σ φ
  | _, k, x, o, w, env, σ, .dia φ => by
    simp only [Formula.absAt_dia, satisfiesAux_dia]
    exact exists_congr fun u ↦ and_congr_right fun _ ↦
      M.satisfiesAux_absAt k x o u env σ φ
  | _, k, x, o, w, env, σ, .box φ => by
    simp only [Formula.absAt_box, satisfiesAux_box]
    exact forall₂_congr fun u _ ↦ M.satisfiesAux_absAt k x o u env σ φ

theorem Model.satisfies_abs0 (M : Model.{w, u} Con Rel) (x : Var) (o : M.U) (w : M.W)
    (σ : Var → M.U) (φ : Formula Var Con Rel 0) :
    M.SatisfiesAux w (Fin.cons o Fin.elim0) σ (φ.abs0 x) ↔
      M.Satisfies w (by classical exact Function.update σ x o) φ := by
  rw [Model.satisfies_def]
  simpa using M.satisfiesAux_absAt 0 x o w Fin.elim0 σ φ

@[simp] theorem Model.satisfies_boxIter (M : Model.{w, u} Con Rel) (n : ℕ) (w : M.W)
    (σ : Var → M.U) (φ : Formula Var Con Rel 0) :
    M.Satisfies w σ (φ.boxIter n) ↔
      ∀ u : M.W, (w, u) ∈ RelPow M.R n → M.Satisfies u σ φ := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    simp only [Formula.boxIter_succ, Model.satisfies_def, satisfiesAux_box]
    constructor
    · intro h u ⟨v, hwv, hvu⟩
      exact (ih v).mp (by simpa [Model.satisfies_def] using h v hwv) u hvu
    · intro h v hwv
      exact (by simpa [Model.satisfies_def] using (ih v).mpr fun u hvu ↦ h u ⟨v, hwv, hvu⟩)

@[simp] theorem Model.satisfies_diaIter (M : Model.{w, u} Con Rel) (k : ℕ) (w : M.W)
    (σ : Var → M.U) (φ : Formula Var Con Rel 0) :
    M.Satisfies w σ (φ.diaIter k) ↔
      ∃ u : M.W, (w, u) ∈ RelPow M.R k ∧ M.Satisfies u σ φ := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    simp only [Formula.diaIter_succ, Model.satisfies_def, satisfiesAux_dia]
    constructor
    · rintro ⟨v, hwv, hv⟩
      obtain ⟨u, hvu, hu⟩ := (ih v).mp (by simpa [Model.satisfies_def] using hv)
      exact ⟨u, ⟨v, hwv, hvu⟩, hu⟩
    · rintro ⟨u, ⟨v, hwv, hvu⟩, hu⟩
      exact ⟨v, hwv, by simpa [Model.satisfies_def] using (ih v).mpr ⟨u, hvu, hu⟩⟩

/-- A formula is true at world `w` of `M` iff satisfied for every assignment `σ`. -/
def Model.TrueAtWorld (M : Model.{w, u} Con Rel) (w : M.W) (φ : Formula Var Con Rel 0) : Prop :=
  ∀ σ : Var → M.U, M.Satisfies w σ φ

@[simp] theorem Model.trueAtWorld_iff (M : Model.{w, u} Con Rel) (w : M.W)
    (φ : Formula Var Con Rel 0) :
    M.TrueAtWorld w φ ↔ ∀ σ : Var → M.U, M.Satisfies w σ φ := by
  conv_lhs => unfold Model.TrueAtWorld

/-- A formula is true in model `M` iff true at every world of `M`. -/
def Model.TrueInModel (M : Model.{w, u} Con Rel) (φ : Formula Var Con Rel 0) : Prop :=
  ∀ w : M.W, M.TrueAtWorld w φ

@[simp] theorem Model.trueInModel_iff (M : Model.{w, u} Con Rel) (φ : Formula Var Con Rel 0) :
    M.TrueInModel φ ↔ ∀ w : M.W, M.TrueAtWorld w φ := by
  conv_lhs => unfold Model.TrueInModel

/-- A formula is false in model `M` iff not true at some world of `M`. -/
def Model.FalseInModel (M : Model.{w, u} Con Rel) (φ : Formula Var Con Rel 0) : Prop :=
  ∃ w : M.W, ¬ M.TrueAtWorld w φ

theorem Model.falseInModel_iff_not_trueInModel (M : Model.{w, u} Con Rel)
    (φ : Formula Var Con Rel 0) :
    M.FalseInModel φ ↔ ¬ M.TrueInModel φ := by
  unfold Model.FalseInModel Model.TrueInModel
  simp

/-- A formula is valid relative to a class of frames `FC` iff true in every model based on a frame
in `FC` (`body-prelims2.tex:110`). -/
def ValidOnFrameClass (FC : Set Frame.{w, u}) (φ : Formula Var Con Rel 0) : Prop :=
  ∀ M : Model.{w, u} Con Rel, M.toFrame ∈ FC → M.TrueInModel φ

theorem validOnFrameClass_iff (FC : Set Frame.{w, u}) (φ : Formula Var Con Rel 0) :
    ValidOnFrameClass FC φ ↔ ∀ M : Model.{w, u} Con Rel, M.toFrame ∈ FC → M.TrueInModel φ := by
  conv_lhs => unfold ValidOnFrameClass

/-- The quantified modal logic `Q°.K(C)` (`body-prelims2.tex:183`). -/
def QML (C : Set FrameCond) : Set (Formula Var Con Rel 0) :=
  {φ | ValidOnFrameClass (FrameClass.{w, u} C) φ}

@[simp] theorem mem_qml_iff {C : Set FrameCond} {φ : Formula Var Con Rel 0} :
    φ ∈ (QML.{u₁, u₂, u₃, w, u} C : Set (Formula Var Con Rel 0)) ↔
      ValidOnFrameClass (FrameClass.{w, u} C) φ := by
  conv_lhs => unfold QML
  rw [Set.mem_ofPred_eq]

end

end FormulaEval

section ConnectedModels

variable {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

public section

/-- A model is connected iff every pair of worlds is joined by an undirected `R`-path
(`body-prelims2.tex:117`). -/
def Model.IsConnected (M : Model.{w, u} Con Rel) : Prop :=
  ∀ w u : M.W, Relation.EqvGen (fun a b : M.W ↦ (a, b) ∈ M.R) w u

theorem Model.isConnected_iff (M : Model.{w, u} Con Rel) :
    M.IsConnected ↔ ∀ w u : M.W, Relation.EqvGen (fun a b : M.W ↦ (a, b) ∈ M.R) w u := by
  conv_lhs => unfold Model.IsConnected

private abbrev connectedSubmodel (M : Model.{w, u} Con Rel) (w₀ : M.W) : Model.{w, u} Con Rel where
  W := {w : M.W // Relation.EqvGen (fun a b : M.W ↦ (a, b) ∈ M.R) w₀ w}
  w_nonempty := ⟨⟨w₀, Relation.EqvGen.refl w₀⟩⟩
  R := {p | (p.1.1, p.2.1) ∈ M.R}
  U := M.U
  u_nonempty := M.u_nonempty
  D w := M.D w.1
  predInterp w := M.predInterp w.1
  constInterp w := M.constInterp w.1
  constInterp_rigid a hwv := M.constInterp_rigid a hwv

private theorem connectedSubmodel_isConnected (M : Model.{w, u} Con Rel) (w₀ : M.W) :
    (connectedSubmodel M w₀).IsConnected := by
  have eqv_sub : ∀ {a b : M.W} (h : Relation.EqvGen (fun x y ↦ (x, y) ∈ M.R) a b)
      (ha : Relation.EqvGen (fun x y ↦ (x, y) ∈ M.R) w₀ a),
      Relation.EqvGen (fun x y ↦ (x, y) ∈ (connectedSubmodel M w₀).R) ⟨a, ha⟩
        ⟨b, Relation.EqvGen.trans _ _ _ ha h⟩ := by
    intro a b h
    induction h with
    | rel x y hxy =>
      intro hx
      exact Relation.EqvGen.rel _ _ hxy
    | refl _ =>
      intro _; exact Relation.EqvGen.refl _
    | symm x y hxy ih =>
      intro hy
      have hx : Relation.EqvGen (fun a b ↦ (a, b) ∈ M.R) w₀ x :=
        Relation.EqvGen.trans _ _ _ hy (Relation.EqvGen.symm _ _ hxy)
      exact Relation.EqvGen.symm _ _ (ih hx)
    | trans x y z hxy _ ih₁ ih₂ =>
      intro hx
      exact Relation.EqvGen.trans _ _ _ (ih₁ hx)
        (ih₂ (Relation.EqvGen.trans _ _ _ hx hxy))
  intro ⟨w, hw⟩ ⟨u, hu⟩
  have hw' := eqv_sub (Relation.EqvGen.symm _ _ hw) hw
  have hu' := eqv_sub hu (Relation.EqvGen.refl w₀)
  exact Relation.EqvGen.trans _ _ _ hw' hu'

private theorem evalScopedTerm_connectedSubmodel (M : Model.{w, u} Con Rel) (w₀ : M.W)
    {n : ℕ} (w : (connectedSubmodel M w₀).W) (env : Fin n → M.U) (σ : Var → M.U)
    (t : ScopedTerm Var Con n) :
    (connectedSubmodel M w₀).evalScopedTerm w env σ t = M.evalScopedTerm w.1 env σ t := by
  cases t with
  | inl i => simp
  | inr s =>
    cases s with
    | fvar x => simp
    | con a => simp

private theorem satisfiesAux_connectedSubmodel (M : Model.{w, u} Con Rel) (w₀ : M.W) :
    {n : ℕ} → (w : (connectedSubmodel M w₀).W) → (env : Fin n → M.U) → (σ : Var → M.U) →
    (φ : Formula Var Con Rel n) →
    ((connectedSubmodel M w₀).SatisfiesAux w env σ φ ↔ M.SatisfiesAux w.1 env σ φ)
  | _, w, env, σ, .pred P ts => by
    rw [(connectedSubmodel M w₀).satisfiesAux_pred, M.satisfiesAux_pred]
    simp_rw [evalScopedTerm_connectedSubmodel]
  | _, w, env, σ, .npred P ts => by
    rw [(connectedSubmodel M w₀).satisfiesAux_npred, M.satisfiesAux_npred]
    simp_rw [evalScopedTerm_connectedSubmodel]
  | _, w, env, σ, .eq t₁ t₂ => by
    rw [(connectedSubmodel M w₀).satisfiesAux_eq, M.satisfiesAux_eq,
      evalScopedTerm_connectedSubmodel, evalScopedTerm_connectedSubmodel]
  | _, w, env, σ, .neq t₁ t₂ => by
    rw [(connectedSubmodel M w₀).satisfiesAux_neq, M.satisfiesAux_neq,
      evalScopedTerm_connectedSubmodel, evalScopedTerm_connectedSubmodel]
  | _, w, env, σ, .or φ ψ => by
    rw [(connectedSubmodel M w₀).satisfiesAux_or, M.satisfiesAux_or,
      satisfiesAux_connectedSubmodel M w₀ w env σ φ,
      satisfiesAux_connectedSubmodel M w₀ w env σ ψ]
  | _, w, env, σ, .and φ ψ => by
    rw [(connectedSubmodel M w₀).satisfiesAux_and, M.satisfiesAux_and,
      satisfiesAux_connectedSubmodel M w₀ w env σ φ,
      satisfiesAux_connectedSubmodel M w₀ w env σ ψ]
  | _, w, env, σ, .ex φ => by
    rw [(connectedSubmodel M w₀).satisfiesAux_ex, M.satisfiesAux_ex]
    exact exists_congr fun o ↦ and_congr_right fun _ ↦
      satisfiesAux_connectedSubmodel M w₀ w (Fin.cons o env) σ φ
  | _, w, env, σ, .all φ => by
    rw [(connectedSubmodel M w₀).satisfiesAux_all, M.satisfiesAux_all]
    exact forall₂_congr fun o _ ↦
      satisfiesAux_connectedSubmodel M w₀ w (Fin.cons o env) σ φ
  | _, w, env, σ, .dia φ => by
    rw [(connectedSubmodel M w₀).satisfiesAux_dia, M.satisfiesAux_dia]
    refine ⟨fun ⟨u, hwu, hu⟩ ↦ ⟨u.1, hwu, (satisfiesAux_connectedSubmodel M w₀ u env σ φ).mp hu⟩,
      fun ⟨u, hwu, hu⟩ ↦ ?_⟩
    have hu_conn := Relation.EqvGen.trans _ _ _ w.2 (Relation.EqvGen.rel _ _ hwu)
    exact ⟨⟨u, hu_conn⟩, hwu, (satisfiesAux_connectedSubmodel M w₀ ⟨u, hu_conn⟩ env σ φ).mpr hu⟩
  | _, w, env, σ, .box φ => by
    rw [(connectedSubmodel M w₀).satisfiesAux_box, M.satisfiesAux_box]
    refine ⟨fun h u hwu ↦ ?_, fun h u hwu ↦ ?_⟩
    · have hu_conn := Relation.EqvGen.trans _ _ _ w.2 (Relation.EqvGen.rel _ _ hwu)
      exact (satisfiesAux_connectedSubmodel M w₀ ⟨u, hu_conn⟩ env σ φ).mp (h ⟨u, hu_conn⟩ hwu)
    · exact (satisfiesAux_connectedSubmodel M w₀ u env σ φ).mpr (h u.1 hwu)

/-- Proposition 2.1(1) (`prop:eq-sat-global`): a formula is false in a model iff it is false in a
connected model. -/
theorem prop_eq_sat_global_one (φ : Formula Var Con Rel 0) :
    (∃ M : Model.{w, u} Con Rel, M.FalseInModel φ) ↔
      (∃ M : Model.{w, u} Con Rel, M.IsConnected ∧ M.FalseInModel φ) := by
  refine ⟨?_, fun ⟨M, _, hM⟩ ↦ ⟨M, hM⟩⟩
  rintro ⟨M, w₀, hw₀⟩
  refine ⟨connectedSubmodel M w₀, connectedSubmodel_isConnected M w₀,
    ⟨w₀, Relation.EqvGen.refl w₀⟩, fun htrue ↦ hw₀ fun σ ↦ ?_⟩
  have h1 : (connectedSubmodel M w₀).Satisfies ⟨w₀, Relation.EqvGen.refl w₀⟩ σ φ := htrue σ
  rw [Model.satisfies_def] at h1 ⊢
  exact (satisfiesAux_connectedSubmodel M w₀ ⟨w₀, Relation.EqvGen.refl w₀⟩
    Fin.elim0 σ φ).mp h1

/-- Proposition 2.1(2) (`prop:eq-sat-global`): in a connected model `M`, an equality literal
holds at world `w` iff it holds at every world `u`. -/
theorem prop_eq_sat_global_two {M : Model.{w, u} Con Rel} (hconn : M.IsConnected)
    (w : M.W) (σ : Var → M.U) {E : Formula Var Con Rel 0} (hE : E.IsEqLiteral) :
    M.Satisfies w σ E ↔ ∀ u : M.W, M.Satisfies u σ E := by
  refine ⟨fun hw u ↦ ?_, fun hu ↦ hu w⟩
  have hwu := hconn w u
  cases E with
  | eq t s =>
    cases t with
    | inl i => exact Fin.elim0 i
    | inr t =>
      cases s with
      | inl i => exact Fin.elim0 i
      | inr s =>
        simp only [Model.satisfies_def, Model.satisfiesAux_eq, Model.evalScopedTerm_inr] at hw ⊢
        rw [← M.evalTerm_eq_of_eqvGen hwu σ t, ← M.evalTerm_eq_of_eqvGen hwu σ s]
        exact hw
  | neq t s =>
    cases t with
    | inl i => exact Fin.elim0 i
    | inr t =>
      cases s with
      | inl i => exact Fin.elim0 i
      | inr s =>
        simp only [Model.satisfies_def, Model.satisfiesAux_neq, Model.evalScopedTerm_inr] at hw ⊢
        rw [← M.evalTerm_eq_of_eqvGen hwu σ t, ← M.evalTerm_eq_of_eqvGen hwu σ s]
        exact hw
  | pred _ _ | npred _ _ | or _ _ | and _ _ | ex _ | all _ | dia _ | box _ =>
    simp at hE

end

end ConnectedModels

end Papers.arxiv_2604_18403
