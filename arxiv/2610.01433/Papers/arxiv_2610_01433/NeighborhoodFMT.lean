module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, "Closure Semantics for Weak
   Modal Logics: Completeness and Representations", arXiv:2610.01433,
   https://arxiv.org/abs/2610.01433v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NeighborhoodModal.Defs
public import Papers.arxiv_2610_01433.Correspondence

/-!
# Neighborhood and FMT Model Representations of Closure Models

This module formalizes Subsections 4.1 and 4.2 (`main.tex:614-839`) of Yuki Nishimura,
*Closure Semantics for Weak Modal Logics: Completeness and Representations*
(`arXiv:2610.01433v2`), under standard Lean axioms.

Subsection 4.1 constructs truth-preserving translations $f_N$ (`nbhdToClosure`) and $g_N$
(`closureToNbhd`) between Scott–Montague neighborhood models $\mathbf{NM}$ (backed by
`NeighborhoodFrame`) and closure models $\mathbf{CM}_{\mathsf{E}}$ satisfying
$(\mathsf{E}_{\mathcal{M}})$, yielding $\mathsf{Log}(\mathbf{NM}) =
\mathsf{Log}(\mathbf{CM}_{\mathsf{E}})$. Subsection 4.2 constructs truth-preserving translations
$f_F$ (`fmtToClosure`) and $g_F$ (`closureToFMT`) between Fitting–Marek–Truszczyński (FMT) models
$\mathbf{FM}$ (backed by `Formula K → SetRel W W`) and closure models $\mathbf{CM}_{\mathsf{G}}$
satisfying $(\mathsf{G}_{\mathcal{M}})$, yielding $\mathsf{Log}(\mathbf{FM}) =
\mathsf{Log}(\mathbf{CM}_{\mathsf{G}})$.

## Main declarations

- `NeighborhoodModel`, `NeighborhoodModel.nhds`, `NeighborhoodModel.ofLocal`,
  `NeighborhoodModel.Satisfies`, `NeighborhoodModel.truthSet`, `NeighborhoodModel.Valid`,
  `NeighborhoodModel.logic`, `logicOfNeighborhoodModelsUniv`, `logicOfNeighborhoodModels`:
  neighborhood models, satisfaction, truth sets, validity, and `ModalFormula` bridges.
- `nbhdToClosure`, `nbhdToClosure_satisfies_iff`, `nbhdToClosure_satisfiesModelE`,
  `closureToNbhd`, `mem_cl_iff_of_truthSet_eq`, `closureToNbhd_satisfies_iff`,
  `neighborhood_closure_representation`, `logicOfNeighborhoodModels_eq_logicOfClosureModels_EM`:
  translations $f_N, g_N$, representation theorem, and $\mathsf{Log}(\mathbf{NM}) =
  \mathsf{Log}(\mathbf{CM}_{\mathsf{E}})$.
- `FMTFrame`, `FMTModel`, `FMTModel.Satisfies`, `FMTModel.truthSet`, `FMTModel.Valid`,
  `FMTModel.logic`, `logicOfFMTModelsUniv`, `logicOfFMTModels`: FMT frames, models, and validity.
- `fmtToClosure`, `fmtToClosure_satisfies_iff`, `fmtToClosure_satisfiesModelG`, `closureToFMT`,
  `closureToFMT_rel_succ`, `closureToFMT_satisfies_iff`, `fmt_closure_representation`,
  `logicOfFMTModels_eq_logicOfClosureModels_GM`: translations $f_F, g_F$, representation theorem,
  and $\mathsf{Log}(\mathbf{FM}) = \mathsf{Log}(\mathbf{CM}_{\mathsf{G}})$.

## Source correspondence

- Subsection 4.1 (`\label{subsec:closure-and-neighborhood}`, `main.tex:614-719`): Definitions at
  `main.tex:621-640` (`NeighborhoodModel`, `NeighborhoodModel.Satisfies`), Definition 4.4
  (`\label{def:neighborhood-to-closure-function}`, `nbhdToClosure`), Lemma 4.5
  (`\label{lem:neighborhood-to-closure-preserving}`, `nbhdToClosure_satisfies_iff`), Lemma 4.6
  (`\label{lem:neighborhood-has-E}`, `nbhdToClosure_satisfiesModelE`), Definition 4.7
  (`\label{def:closure-to-neighborhood-function}`, `closureToNbhd`), Lemma 4.8
  (`\label{lem:truthset-to-closure-by-E}`, `mem_cl_iff_of_truthSet_eq`), Lemma 4.9
  (`\label{lem:closure-to-neighborhood-preserving}`, `closureToNbhd_satisfies_iff`), Theorem 4.10
  (`\label{thm:neighborhood-closure-representation}`, `neighborhood_closure_representation`), and
  Corollary 4.11 (`\label{cor:neighborhood-closure-equivalence}`,
  `logicOfNeighborhoodModelsUniv_eq_logicOfClosureModelsUniv_EM`,
  `logicOfNeighborhoodModels_eq_logicOfClosureModels_EM`).
- Subsection 4.2 (`\label{subsec:closure-and-FMT}`, `main.tex:720-839`): Definitions 4.12–4.13
  (`\label{def:FMT model}`, `FMTFrame`, `FMTModel`,
  `FMTModel.Satisfies`), Definition 4.14 (`\label{def:FMT-to-closure-function}`, `fmtToClosure`,
  `mem_fmtToClosure_gen_iff`), Lemma 4.15 (`\label{lem:FMT-to-closure-preserving}`,
  `fmtToClosure_satisfies_iff`), Lemma 4.16 (`\label{lem:FMT-has-G}`,
  `fmtToClosure_satisfiesModelG`), Definition 4.17 (`\label{def:closure-to-FMT-function}`,
  `closureToFMT`, `closureToFMT_rel_succ`), Lemma 4.18 (`\label{lem:closure-to-FMT-preserving}`,
  `closureToFMT_satisfies_iff`), Theorem 4.19 (`\label{thm:FMT-closure-representation}`,
  `fmt_closure_representation`), and Corollary 4.20 (`\label{cor:FMT-closure-equivalence}`,
  `logicOfFMTModelsUniv_eq_logicOfClosureModelsUniv_GM`,
  `logicOfFMTModels_eq_logicOfClosureModels_GM`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_01433

universe u w

/-! ### Neighborhood Models and Closure Models -/

/-- A neighborhood model $\mathcal{M}_N = (W, N, V)$ on a nonempty world type `W`, backed by the
canonical `NeighborhoodFrame W` carrier and an atomic valuation `val : K → Set W`. -/
@[ext]
structure NeighborhoodModel (K : Type u) (W : Type w) where
  /-- The set of possible worlds $W$ is nonempty. -/
  [nonempty : Nonempty W]
  /-- Underlying Scott–Montague neighborhood frame on $W$. -/
  frame : NeighborhoodFrame W
  /-- Atomic valuation $V : \mathbf{Prop} \to \mathcal{P}(W)$. -/
  val : K → Set W

namespace NeighborhoodModel

variable {K : Type u} {W : Type w}

/-- Local neighborhood assignment $N : W \to \mathcal{P}(\mathcal{P}(W))$ of a neighborhood
model. -/
def nhds (M : NeighborhoodModel K W) (w : W) : Set (Set W) := M.frame.toLocal w

lemma nhds_def (M : NeighborhoodModel K W) (w : W) : M.nhds w = M.frame.toLocal w := by rfl

/-- Membership in `M.nhds w` coincides with global necessity `w ∈ M.frame.box X`. -/
@[simp, grind =]
theorem mem_nhds_iff {M : NeighborhoodModel K W} {w : W} {X : Set W} :
    X ∈ M.nhds w ↔ w ∈ M.frame.box X := by
  rw [nhds_def, NeighborhoodFrame.mem_toLocal_iff]

/-- Construct a neighborhood model $(W, N, V)$ directly from a local neighborhood function
`N : W → Set (Set W)` and an atomic valuation `V : K → Set W`. -/
def ofLocal [Nonempty W] (N : W → Set (Set W)) (V : K → Set W) : NeighborhoodModel K W where
  frame := NeighborhoodFrame.ofLocal N
  val := V

lemma ofLocal_def [Nonempty W] (N : W → Set (Set W)) (V : K → Set W) :
    ofLocal N V = { frame := NeighborhoodFrame.ofLocal N, val := V } := by rfl

@[simp, grind =] theorem ofLocal_frame [Nonempty W] (N : W → Set (Set W)) (V : K → Set W) :
    (ofLocal N V).frame = NeighborhoodFrame.ofLocal N := by rfl
@[simp, grind =] theorem ofLocal_val [Nonempty W] (N : W → Set (Set W)) (V : K → Set W) :
    (ofLocal N V).val = V := by rfl

/-- The local neighborhood assignment of `ofLocal N V` at `w` is `N w`. -/
@[simp, grind =]
theorem ofLocal_nhds [Nonempty W] (N : W → Set (Set W)) (V : K → Set W) (w : W) :
    (ofLocal N V).nhds w = N w := by
  rw [nhds_def, ofLocal_frame, NeighborhoodFrame.toLocal_ofLocal]

@[simp]
theorem ofLocal_nhds_self (M : NeighborhoodModel K W) :
    @ofLocal K W M.nonempty M.nhds M.val = M := by
  ext : 1
  · change NeighborhoodFrame.ofLocal M.frame.toLocal = M.frame
    exact NeighborhoodFrame.ofLocal_toLocal M.frame
  · rfl

/-- Pointwise satisfaction relation $\mathcal{M}_N, w \models \varphi$ in a neighborhood model,
interpreting $\Box \varphi$ by $\llbracket \varphi \rrbracket_{\mathcal{M}_N} \in N(w)$. -/
def Satisfies (M : NeighborhoodModel K W) (w : W) : Formula K → Prop
  | .var p => w ∈ M.val p
  | .top => True
  | .neg φ => ¬ Satisfies M w φ
  | .imp φ ψ => Satisfies M w φ → Satisfies M w ψ
  | .box φ => {v : W | Satisfies M v φ} ∈ M.nhds w

/-- Truth set $\llbracket \varphi \rrbracket_{\mathcal{M}_N} = \{w \in W \mid \mathcal{M}_N, w
\models \varphi\}$ of a formula in a neighborhood model. -/
def truthSet (M : NeighborhoodModel K W) (φ : Formula K) : Set W := {w : W | M.Satisfies w φ}

lemma truthSet_def (M : NeighborhoodModel K W) (φ : Formula K) :
    M.truthSet φ = {w : W | M.Satisfies w φ} := by rfl

@[simp, grind =] theorem mem_truthSet_iff {M : NeighborhoodModel K W} {φ : Formula K} {w : W} :
    w ∈ M.truthSet φ ↔ M.Satisfies w φ := by rfl

lemma satisfies_def (M : NeighborhoodModel K W) (w : W) (φ : Formula K) :
    M.Satisfies w φ = match φ with
      | .var p => w ∈ M.val p | .top => True | .neg ψ => ¬ M.Satisfies w ψ
      | .imp ψ χ => M.Satisfies w ψ → M.Satisfies w χ
      | .box ψ => M.truthSet ψ ∈ M.nhds w := by
  cases φ <;> rfl

@[simp, grind =] theorem satisfies_var (M : NeighborhoodModel K W) (w : W) (p : K) :
    M.Satisfies w (.var p) ↔ w ∈ M.val p := by rfl
@[simp] theorem satisfies_top (M : NeighborhoodModel K W) (w : W) : M.Satisfies w .top := trivial
@[simp, grind =] theorem satisfies_neg (M : NeighborhoodModel K W) (w : W) (φ : Formula K) :
    M.Satisfies w φ.neg ↔ ¬ M.Satisfies w φ := by rfl
@[simp, grind =] theorem satisfies_imp (M : NeighborhoodModel K W) (w : W) (φ ψ : Formula K) :
    M.Satisfies w (φ.imp ψ) ↔ (M.Satisfies w φ → M.Satisfies w ψ) := by rfl
@[simp, grind =] theorem satisfies_box (M : NeighborhoodModel K W) (w : W) (φ : Formula K) :
    M.Satisfies w φ.box ↔ M.truthSet φ ∈ M.nhds w := by rfl
@[simp] theorem satisfies_bot (M : NeighborhoodModel K W) (w : W) : ¬ M.Satisfies w .bot := by
  simp [Formula.bot_def]

@[simp, grind =] theorem satisfies_and (M : NeighborhoodModel K W) (w : W) (φ ψ : Formula K) :
    M.Satisfies w (φ.and ψ) ↔ M.Satisfies w φ ∧ M.Satisfies w ψ := by
  classical simp only [Formula.and_def, satisfies_neg, satisfies_imp]; tauto
@[simp, grind =] theorem satisfies_or (M : NeighborhoodModel K W) (w : W) (φ ψ : Formula K) :
    M.Satisfies w (φ.or ψ) ↔ M.Satisfies w φ ∨ M.Satisfies w ψ := by
  classical simp only [Formula.or_def, satisfies_imp, satisfies_neg]; tauto
@[simp, grind =] theorem satisfies_iff (M : NeighborhoodModel K W) (w : W) (φ ψ : Formula K) :
    M.Satisfies w (φ.iff ψ) ↔ (M.Satisfies w φ ↔ M.Satisfies w ψ) := by
  simp only [Formula.iff_def, satisfies_and, satisfies_imp]; tauto
@[simp, grind =] theorem satisfies_dia (M : NeighborhoodModel K W) (w : W) (φ : Formula K) :
    M.Satisfies w φ.dia ↔ ¬ M.Satisfies w φ.neg.box := by
  rw [Formula.dia_def, satisfies_neg]

@[simp, grind =] theorem truthSet_var (M : NeighborhoodModel K W) (p : K) :
    M.truthSet (.var p) = M.val p := by rfl
@[simp, grind =] theorem truthSet_top (M : NeighborhoodModel K W) :
    M.truthSet .top = Set.univ := by rfl
@[simp, grind =] theorem truthSet_neg (M : NeighborhoodModel K W) (φ : Formula K) :
    M.truthSet φ.neg = (M.truthSet φ)ᶜ := by rfl
@[simp, grind =] theorem truthSet_imp (M : NeighborhoodModel K W) (φ ψ : Formula K) :
    M.truthSet (φ.imp ψ) = (M.truthSet φ)ᶜ ∪ M.truthSet ψ := by
  classical ext w; simp [imp_iff_not_or]
@[simp, grind =] theorem truthSet_and (M : NeighborhoodModel K W) (φ ψ : Formula K) :
    M.truthSet (φ.and ψ) = M.truthSet φ ∩ M.truthSet ψ := by ext w; simp
@[simp, grind =] theorem truthSet_box (M : NeighborhoodModel K W) (φ : Formula K) :
    M.truthSet φ.box = M.frame.box (M.truthSet φ) := by ext w; simp

/-- Truth-set agreement between `NeighborhoodModel.truthSet` and `ModalFormula.nbhdTruthSet`
along `Formula.toModalFormula`. -/
theorem truthSet_eq_nbhdTruthSet (M : NeighborhoodModel K W) (φ : Formula K) :
    M.truthSet φ = φ.toModalFormula.nbhdTruthSet M.frame M.val := by
  induction φ with
  | var _ | top => simp
  | neg _ ih => simp [ih]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ ih => simp [ih]

/-- Evaluating `ModalFormula.nbhdTruthSet` on `φ.toModalFormula` yields `M.truthSet φ`. -/
@[simp, grind =] theorem nbhdTruthSet_toModalFormula (M : NeighborhoodModel K W) (φ : Formula K) :
    φ.toModalFormula.nbhdTruthSet M.frame M.val = M.truthSet φ :=
  (M.truthSet_eq_nbhdTruthSet φ).symm

/-- Pointwise satisfaction agreement between `NeighborhoodModel.Satisfies` and
`ModalFormula.NbhdSatisfies` along `Formula.toModalFormula`. -/
theorem satisfies_iff_nbhdSatisfies (M : NeighborhoodModel K W) (w : W) (φ : Formula K) :
    M.Satisfies w φ ↔ φ.toModalFormula.NbhdSatisfies M.frame M.val w := by
  rw [← mem_truthSet_iff, truthSet_eq_nbhdTruthSet, ModalFormula.nbhdSatisfies_iff]

/-- Evaluating `ModalFormula.NbhdSatisfies` on `φ.toModalFormula` coincides with
`M.Satisfies w φ`. -/
@[simp, grind =] theorem nbhdSatisfies_toModalFormula (M : NeighborhoodModel K W) (w : W)
    (φ : Formula K) : φ.toModalFormula.NbhdSatisfies M.frame M.val w ↔ M.Satisfies w φ :=
  (M.satisfies_iff_nbhdSatisfies w φ).symm

/-- Model validity $\mathcal{M}_N \models \varphi$: $\mathcal{M}_N, w \models \varphi$ for every
world $w \in W$. -/
def Valid (M : NeighborhoodModel K W) (φ : Formula K) : Prop := ∀ w : W, M.Satisfies w φ
lemma valid_def (M : NeighborhoodModel K W) (φ : Formula K) :
    M.Valid φ = ∀ w : W, M.Satisfies w φ := by rfl
@[simp, grind =] theorem valid_iff {M : NeighborhoodModel K W} {φ : Formula K} :
    M.Valid φ ↔ ∀ w : W, M.Satisfies w φ := by rfl
theorem valid_iff_truthSet_eq_univ {M : NeighborhoodModel K W} {φ : Formula K} :
    M.Valid φ ↔ M.truthSet φ = Set.univ := by simp [Set.eq_univ_iff_forall]

/-- The logic $\mathsf{Log}(\mathcal{M}_N) = \{\varphi \in \mathbf{MF} \mid \mathcal{M}_N \models
\varphi\}$ of a neighborhood model. -/
def logic (M : NeighborhoodModel K W) : Set (Formula K) := {φ : Formula K | M.Valid φ}
lemma logic_def (M : NeighborhoodModel K W) : M.logic = {φ : Formula K | M.Valid φ} := by rfl
@[simp, grind =] theorem mem_logic_iff {M : NeighborhoodModel K W} {φ : Formula K} :
    φ ∈ M.logic ↔ M.Valid φ := by rfl

end NeighborhoodModel

/-- The logic $\mathsf{Log}(\mathbf{NM})$ of the class of all neighborhood models over worlds in
`Type w`. -/
def logicOfNeighborhoodModelsUniv {K : Type u} : Set (Formula K) :=
  {φ : Formula K | ∀ (W : Type w) (M : NeighborhoodModel K W), M.Valid φ}
lemma logicOfNeighborhoodModelsUniv_def {K : Type u} :
    logicOfNeighborhoodModelsUniv.{u, w} =
      {φ : Formula K | ∀ (W : Type w) (M : NeighborhoodModel K W), M.Valid φ} := by rfl
@[simp, grind =] theorem mem_logicOfNeighborhoodModelsUniv_iff {K : Type u} {φ : Formula K} :
    φ ∈ logicOfNeighborhoodModelsUniv.{u, w} ↔
      ∀ (W : Type w) (M : NeighborhoodModel K W), M.Valid φ := by rfl

/-- The logic $\mathsf{Log}(\mathbf{NM})$ of all neighborhood models in the formula universe
`Type u`. -/
abbrev logicOfNeighborhoodModels {K : Type u} : Set (Formula K) :=
  logicOfNeighborhoodModelsUniv.{u, u}

section NeighborhoodRepresentation

variable {K : Type u} {W : Type w}

/-- Translation $f_N : \mathbf{NM} \to \mathbf{CM}$ mapping a neighborhood model
$\mathcal{M}_N = (W, N, V)$ to the closure model $(W, G^{f_N}, \mathrm{id}, V)$ with
$G^{f_N}(w) = \{\varphi \in \mathbf{MF} \mid \llbracket \varphi \rrbracket_{\mathcal{M}_N} \in
N(w)\}$. -/
def nbhdToClosure (M : NeighborhoodModel K W) : ClosureModel K W where
  nonempty := M.nonempty
  gen w := {φ : Formula K | M.truthSet φ ∈ M.nhds w}
  cl := idClosure
  val := M.val

lemma nbhdToClosure_def (M : NeighborhoodModel K W) :
    nbhdToClosure M =
      { nonempty := M.nonempty, gen := fun w ↦ {φ : Formula K | M.truthSet φ ∈ M.nhds w}
        cl := idClosure, val := M.val } := by rfl

theorem mem_nbhdToClosure_gen_iff_mem_nhds {M : NeighborhoodModel K W} {w : W} {φ : Formula K} :
    φ ∈ (nbhdToClosure M).gen w ↔ M.truthSet φ ∈ M.nhds w := by rfl

@[simp, grind =] theorem mem_nbhdToClosure_gen_iff {M : NeighborhoodModel K W} {w : W}
    {φ : Formula K} :
    φ ∈ (nbhdToClosure M).gen w ↔ w ∈ M.frame.box (M.truthSet φ) := by
  rw [mem_nbhdToClosure_gen_iff_mem_nhds, NeighborhoodModel.mem_nhds_iff]
@[simp, grind =] theorem nbhdToClosure_cl (M : NeighborhoodModel K W) :
    (nbhdToClosure M).cl = idClosure := by rfl
@[simp, grind =] theorem nbhdToClosure_val (M : NeighborhoodModel K W) :
    (nbhdToClosure M).val = M.val := by rfl

/-- The translation $f_N$ (`nbhdToClosure`) preserves satisfaction at every world for every modal
formula. -/
theorem nbhdToClosure_satisfies_iff (M : NeighborhoodModel K W) (w : W) (φ : Formula K) :
    M.Satisfies w φ ↔ (nbhdToClosure M).Satisfies w φ := by
  induction φ with
  | var p | top => simp
  | neg ψ ih => simp [ih]
  | imp ψ χ ih₁ ih₂ => simp [ih₁, ih₂]
  | box ψ =>
    rw [NeighborhoodModel.satisfies_box, ClosureModel.satisfies_box, nbhdToClosure_cl,
      idClosure_apply, mem_nbhdToClosure_gen_iff_mem_nhds]

@[simp, grind =] theorem nbhdToClosure_truthSet (M : NeighborhoodModel K W) (φ : Formula K) :
    (nbhdToClosure M).truthSet φ = M.truthSet φ := by
  ext w
  simp [ClosureModel.mem_truthSet_iff, NeighborhoodModel.mem_truthSet_iff,
    nbhdToClosure_satisfies_iff]

theorem nbhdToClosure_valid_iff (M : NeighborhoodModel K W) (φ : Formula K) :
    (nbhdToClosure M).Valid φ ↔ M.Valid φ := by
  simp [ClosureModel.valid_iff, NeighborhoodModel.valid_iff, nbhdToClosure_satisfies_iff]

/-- Every closure model $f_N(\mathcal{M}_N)$ produced by `nbhdToClosure` satisfies the model-based
replacement-of-equivalents property $(\mathsf{E}_{\mathcal{M}})$. -/
theorem nbhdToClosure_satisfiesModelE (M : NeighborhoodModel K W) :
    (nbhdToClosure M).SatisfiesModelE := by
  rw [ClosureModel.satisfiesModelE_iff]
  intro w φ ψ hvalid
  have htruth : M.truthSet φ = M.truthSet ψ := by
    ext u
    have hu := ClosureModel.valid_iff.mp hvalid u
    rw [ClosureModel.satisfies_iff, ← nbhdToClosure_satisfies_iff,
      ← nbhdToClosure_satisfies_iff] at hu
    simpa [NeighborhoodModel.mem_truthSet_iff] using hu
  rw [nbhdToClosure_cl, idClosure_apply, mem_nbhdToClosure_gen_iff_mem_nhds,
    mem_nbhdToClosure_gen_iff_mem_nhds, htruth]

/-- Translation $g_N : \mathbf{CM} \to \mathbf{NM}$ mapping a closure model
$\mathcal{M} = (W, G, \mathrm{cl}, V)$ to the neighborhood model $(W, N^{g_N}, V)$ with
$N^{g_N}(w) = \{\llbracket \varphi \rrbracket_{\mathcal{M}} \mid \varphi \in
\mathrm{cl}(G(w))\}$. -/
def closureToNbhd (M : ClosureModel K W) : NeighborhoodModel K W :=
  @NeighborhoodModel.ofLocal K W M.nonempty
    (fun w ↦ {X : Set W | ∃ φ ∈ M.cl (M.gen w), M.truthSet φ = X}) M.val

lemma closureToNbhd_def (M : ClosureModel K W) :
    closureToNbhd M =
      @NeighborhoodModel.ofLocal K W M.nonempty
        (fun w ↦ {X : Set W | ∃ φ ∈ M.cl (M.gen w), M.truthSet φ = X}) M.val := by rfl

@[simp, grind =]
theorem closureToNbhd_nhds (M : ClosureModel K W) (w : W) :
    (closureToNbhd M).nhds w = {X : Set W | ∃ φ ∈ M.cl (M.gen w), M.truthSet φ = X} := by
  let _ : Nonempty W := M.nonempty
  rw [closureToNbhd_def, NeighborhoodModel.ofLocal_nhds]

theorem mem_closureToNbhd_nhds_iff {M : ClosureModel K W} {w : W} {X : Set W} :
    X ∈ (closureToNbhd M).nhds w ↔ ∃ φ ∈ M.cl (M.gen w), M.truthSet φ = X := by
  rw [closureToNbhd_nhds]; rfl

@[simp, grind =] theorem closureToNbhd_val (M : ClosureModel K W) :
    (closureToNbhd M).val = M.val := by rfl

/-- In any closure model satisfying $(\mathsf{E}_{\mathcal{M}})$, formulas with equal truth sets
have identical membership in $\mathrm{cl}(G(w))$ at every world $w$. -/
theorem mem_cl_iff_of_truthSet_eq {M : ClosureModel K W} (hE : M.SatisfiesModelE) (w : W)
    (φ ψ : Formula K) (htruth : M.truthSet φ = M.truthSet ψ) :
    φ ∈ M.cl (M.gen w) ↔ ψ ∈ M.cl (M.gen w) := by
  apply ClosureModel.satisfiesModelE_iff.mp hE w φ ψ
  rw [ClosureModel.valid_iff]
  intro u
  rw [ClosureModel.satisfies_iff, ← ClosureModel.mem_truthSet_iff,
    ← ClosureModel.mem_truthSet_iff, htruth]

/-- For every closure model satisfying $(\mathsf{E}_{\mathcal{M}})$, the translation $g_N$
(`closureToNbhd`) preserves satisfaction at every world for every modal formula. -/
theorem closureToNbhd_satisfies_iff {M : ClosureModel K W} (hE : M.SatisfiesModelE) (w : W)
    (φ : Formula K) :
    M.Satisfies w φ ↔ (closureToNbhd M).Satisfies w φ := by
  induction φ generalizing w with
  | var p | top => simp
  | neg ψ ih => simp [ih w]
  | imp ψ χ ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | box ψ ih =>
    have htruthEq : (closureToNbhd M).truthSet ψ = M.truthSet ψ := by
      ext v
      simp [NeighborhoodModel.mem_truthSet_iff, ClosureModel.mem_truthSet_iff, ih v]
    rw [ClosureModel.satisfies_box, NeighborhoodModel.satisfies_box, htruthEq,
      mem_closureToNbhd_nhds_iff]
    constructor
    · exact fun hψ ↦ ⟨ψ, hψ, rfl⟩
    · rintro ⟨χ, hχ, hEq⟩
      exact (mem_cl_iff_of_truthSet_eq hE w ψ χ hEq.symm).mpr hχ

theorem closureToNbhd_truthSet {M : ClosureModel K W} (hE : M.SatisfiesModelE) (φ : Formula K) :
    (closureToNbhd M).truthSet φ = M.truthSet φ := by
  ext w
  simp [NeighborhoodModel.mem_truthSet_iff, ClosureModel.mem_truthSet_iff,
    closureToNbhd_satisfies_iff hE w φ]

theorem closureToNbhd_valid_iff {M : ClosureModel K W} (hE : M.SatisfiesModelE) (φ : Formula K) :
    (closureToNbhd M).Valid φ ↔ M.Valid φ := by
  simp [NeighborhoodModel.valid_iff, ClosureModel.valid_iff, closureToNbhd_satisfies_iff hE]

/-- Representation theorem between neighborhood models $\mathbf{NM}$ and closure models
$\mathbf{CM}_{\mathsf{E}}$ satisfying $(\mathsf{E}_{\mathcal{M}})$: `nbhdToClosure` ($f_N$) maps
every neighborhood model to a truth-preserving closure model satisfying `SatisfiesModelE`, and
`closureToNbhd` ($g_N$) maps every closure model satisfying `SatisfiesModelE` to a
truth-preserving neighborhood model. -/
theorem neighborhood_closure_representation :
    (∀ M_N : NeighborhoodModel K W,
      (nbhdToClosure M_N).SatisfiesModelE ∧
        ∀ (w : W) (φ : Formula K), M_N.Satisfies w φ ↔ (nbhdToClosure M_N).Satisfies w φ) ∧
    (∀ M : ClosureModel K W, M.SatisfiesModelE →
      ∀ (w : W) (φ : Formula K), M.Satisfies w φ ↔ (closureToNbhd M).Satisfies w φ) :=
  ⟨fun M_N ↦ ⟨nbhdToClosure_satisfiesModelE M_N, nbhdToClosure_satisfies_iff M_N⟩,
    fun _ hE ↦ closureToNbhd_satisfies_iff hE⟩

end NeighborhoodRepresentation

/-- Equivalence of modal logics $\mathsf{Log}(\mathbf{NM}) =
\mathsf{Log}(\mathbf{CM}_{\mathsf{E}})$ across any world universe `Type w`, proved directly from
the truth-preserving representations $f_N$ and $g_N$. -/
theorem logicOfNeighborhoodModelsUniv_eq_logicOfClosureModelsUniv_EM {K : Type u} :
    logicOfNeighborhoodModelsUniv.{u, w} (K := K) =
      logicOfClosureModelsUniv.{u, w} (K := K) {.EM} := by
  ext φ
  simp only [mem_logicOfNeighborhoodModelsUniv_iff, mem_logicOfClosureModelsUniv_iff,
    NeighborhoodModel.valid_iff, ClosureModel.valid_iff]
  constructor
  · intro hNM W M hCond w
    have hE : M.SatisfiesModelE := by
      simpa using ClosureModel.satisfiesAllCond_iff.mp hCond .EM rfl
    exact (neighborhood_closure_representation.2 M hE w φ).mpr (hNM W (closureToNbhd M) w)
  · intro hCM W M_N w
    have ⟨hE, hpres⟩ := neighborhood_closure_representation.1 M_N
    have hCond : (nbhdToClosure M_N).SatisfiesAllCond {.EM} := by
      rw [ClosureModel.satisfiesAllCond_iff]
      rintro _ rfl
      exact (ClosureModel.satisfiesCond_EM _).mpr hE
    exact (hpres w φ).mpr (hCM W (nbhdToClosure M_N) hCond w)

/-- Equivalence of modal logics $\mathsf{Log}(\mathbf{NM}) =
\mathsf{Log}(\mathbf{CM}_{\mathsf{E}})$ in the formula universe `Type u`. -/
theorem logicOfNeighborhoodModels_eq_logicOfClosureModels_EM {K : Type u} :
    logicOfNeighborhoodModels (K := K) = logicOfClosureModels (K := K) {.EM} :=
  logicOfNeighborhoodModelsUniv_eq_logicOfClosureModelsUniv_EM.{u, u}

/-! ### FMT Models and Closure Models -/

/-- A Fitting–Marek–Truszczyński (FMT) frame $\mathcal{F}_F = (W, \{R_\varphi\}_{\varphi \in
\mathbf{MF}})$ on a nonempty world type `W`, assigning a binary accessibility relation
`rel φ : SetRel W W` to each modal formula `φ : Formula K`. -/
@[ext]
structure FMTFrame (K : Type u) (W : Type w) where
  /-- The set of possible worlds $W$ is nonempty. -/
  [nonempty : Nonempty W]
  /-- Formula-indexed binary relation $R_\varphi \subseteq W \times W$. -/
  rel : Formula K → SetRel W W

/-- An FMT model $\mathcal{M}_F = (W, \{R_\varphi\}_{\varphi \in \mathbf{MF}}, V)$ extending an
FMT frame with an atomic valuation `val : K → Set W`. -/
@[ext]
structure FMTModel (K : Type u) (W : Type w) extends FMTFrame K W where
  /-- Atomic valuation $V : \mathbf{Prop} \to \mathcal{P}(W)$. -/
  val : K → Set W

namespace FMTModel

variable {K : Type u} {W : Type w}

/-- Pointwise satisfaction relation $\mathcal{M}_F, w \models \varphi$ in an FMT model, where
$\mathcal{M}_F, w \models \Box \varphi$ holds iff $\mathcal{M}_F, v \models \varphi$ for every
$v \in W$ with $w R_\varphi v$. -/
def Satisfies (M : FMTModel K W) (w : W) : Formula K → Prop
  | .var p => w ∈ M.val p
  | .top => True
  | .neg φ => ¬ Satisfies M w φ
  | .imp φ ψ => Satisfies M w φ → Satisfies M w ψ
  | .box φ => ∀ v : W, (w, v) ∈ M.rel φ → Satisfies M v φ

lemma satisfies_def (M : FMTModel K W) (w : W) (φ : Formula K) :
    M.Satisfies w φ = match φ with
      | .var p => w ∈ M.val p | .top => True | .neg ψ => ¬ M.Satisfies w ψ
      | .imp ψ χ => M.Satisfies w ψ → M.Satisfies w χ
      | .box ψ => ∀ v : W, (w, v) ∈ M.rel ψ → M.Satisfies v ψ := by
  cases φ <;> rfl

@[simp, grind =] theorem satisfies_var (M : FMTModel K W) (w : W) (p : K) :
    M.Satisfies w (.var p) ↔ w ∈ M.val p := by rfl
@[simp] theorem satisfies_top (M : FMTModel K W) (w : W) : M.Satisfies w .top := trivial
@[simp, grind =] theorem satisfies_neg (M : FMTModel K W) (w : W) (φ : Formula K) :
    M.Satisfies w φ.neg ↔ ¬ M.Satisfies w φ := by rfl
@[simp, grind =] theorem satisfies_imp (M : FMTModel K W) (w : W) (φ ψ : Formula K) :
    M.Satisfies w (φ.imp ψ) ↔ (M.Satisfies w φ → M.Satisfies w ψ) := by rfl
@[simp, grind =] theorem satisfies_box (M : FMTModel K W) (w : W) (φ : Formula K) :
    M.Satisfies w φ.box ↔ ∀ v : W, (w, v) ∈ M.rel φ → M.Satisfies v φ := by rfl
@[simp] theorem satisfies_bot (M : FMTModel K W) (w : W) : ¬ M.Satisfies w .bot := by
  simp [Formula.bot_def]

@[simp, grind =] theorem satisfies_and (M : FMTModel K W) (w : W) (φ ψ : Formula K) :
    M.Satisfies w (φ.and ψ) ↔ M.Satisfies w φ ∧ M.Satisfies w ψ := by
  classical simp only [Formula.and_def, satisfies_neg, satisfies_imp]; tauto
@[simp, grind =] theorem satisfies_or (M : FMTModel K W) (w : W) (φ ψ : Formula K) :
    M.Satisfies w (φ.or ψ) ↔ M.Satisfies w φ ∨ M.Satisfies w ψ := by
  classical simp only [Formula.or_def, satisfies_imp, satisfies_neg]; tauto
@[simp, grind =] theorem satisfies_iff (M : FMTModel K W) (w : W) (φ ψ : Formula K) :
    M.Satisfies w (φ.iff ψ) ↔ (M.Satisfies w φ ↔ M.Satisfies w ψ) := by
  simp only [Formula.iff_def, satisfies_and, satisfies_imp]; tauto
@[simp, grind =] theorem satisfies_dia (M : FMTModel K W) (w : W) (φ : Formula K) :
    M.Satisfies w φ.dia ↔ ∃ v : W, (w, v) ∈ M.rel φ.neg ∧ M.Satisfies v φ := by
  classical simp [Formula.dia_def]

/-- Truth set $\llbracket \varphi \rrbracket_{\mathcal{M}_F} = \{w \in W \mid \mathcal{M}_F, w
\models \varphi\}$ of a formula in an FMT model. -/
def truthSet (M : FMTModel K W) (φ : Formula K) : Set W := {w : W | M.Satisfies w φ}
lemma truthSet_def (M : FMTModel K W) (φ : Formula K) :
    M.truthSet φ = {w : W | M.Satisfies w φ} := by rfl
@[simp, grind =] theorem mem_truthSet_iff {M : FMTModel K W} {φ : Formula K} {w : W} :
    w ∈ M.truthSet φ ↔ M.Satisfies w φ := by rfl
@[simp, grind =] theorem truthSet_var (M : FMTModel K W) (p : K) :
    M.truthSet (.var p) = M.val p := by rfl
@[simp, grind =] theorem truthSet_top (M : FMTModel K W) :
    M.truthSet .top = Set.univ := by rfl
@[simp, grind =] theorem truthSet_neg (M : FMTModel K W) (φ : Formula K) :
    M.truthSet φ.neg = (M.truthSet φ)ᶜ := by rfl
@[simp, grind =] theorem truthSet_imp (M : FMTModel K W) (φ ψ : Formula K) :
    M.truthSet (φ.imp ψ) = (M.truthSet φ)ᶜ ∪ M.truthSet ψ := by
  classical ext w; simp [imp_iff_not_or]
@[simp, grind =] theorem truthSet_and (M : FMTModel K W) (φ ψ : Formula K) :
    M.truthSet (φ.and ψ) = M.truthSet φ ∩ M.truthSet ψ := by ext w; simp

/-- Model validity $\mathcal{M}_F \models \varphi$: $\mathcal{M}_F, w \models \varphi$ for every
world $w \in W$. -/
def Valid (M : FMTModel K W) (φ : Formula K) : Prop := ∀ w : W, M.Satisfies w φ
lemma valid_def (M : FMTModel K W) (φ : Formula K) :
    M.Valid φ = ∀ w : W, M.Satisfies w φ := by rfl
@[simp, grind =] theorem valid_iff {M : FMTModel K W} {φ : Formula K} :
    M.Valid φ ↔ ∀ w : W, M.Satisfies w φ := by rfl
theorem valid_iff_truthSet_eq_univ {M : FMTModel K W} {φ : Formula K} :
    M.Valid φ ↔ M.truthSet φ = Set.univ := by simp [Set.eq_univ_iff_forall]

/-- The logic $\mathsf{Log}(\mathcal{M}_F) = \{\varphi \in \mathbf{MF} \mid \mathcal{M}_F \models
\varphi\}$ of an FMT model. -/
def logic (M : FMTModel K W) : Set (Formula K) := {φ : Formula K | M.Valid φ}
lemma logic_def (M : FMTModel K W) : M.logic = {φ : Formula K | M.Valid φ} := by rfl
@[simp, grind =] theorem mem_logic_iff {M : FMTModel K W} {φ : Formula K} :
    φ ∈ M.logic ↔ M.Valid φ := by rfl

end FMTModel

/-- The logic $\mathsf{Log}(\mathbf{FM})$ of the class of all FMT models over worlds in
`Type w`. -/
def logicOfFMTModelsUniv {K : Type u} : Set (Formula K) :=
  {φ : Formula K | ∀ (W : Type w) (M : FMTModel K W), M.Valid φ}
lemma logicOfFMTModelsUniv_def {K : Type u} :
    logicOfFMTModelsUniv.{u, w} =
      {φ : Formula K | ∀ (W : Type w) (M : FMTModel K W), M.Valid φ} := by rfl
@[simp, grind =] theorem mem_logicOfFMTModelsUniv_iff {K : Type u} {φ : Formula K} :
    φ ∈ logicOfFMTModelsUniv.{u, w} ↔
      ∀ (W : Type w) (M : FMTModel K W), M.Valid φ := by rfl

/-- The logic $\mathsf{Log}(\mathbf{FM})$ of all FMT models in the formula universe `Type u`. -/
abbrev logicOfFMTModels {K : Type u} : Set (Formula K) :=
  logicOfFMTModelsUniv.{u, u}

section FMTRepresentation

variable {K : Type u} {W : Type w}

/-- Translation $f_F : \mathbf{FM} \to \mathbf{CM}$ mapping an FMT model
$\mathcal{M}_F = (W, \{R_\varphi\}_{\varphi \in \mathbf{MF}}, V)$ to the closure model
$(W, G^{f_F}, \mathrm{id}, V)$ with
$G^{f_F}(w) = \{\varphi \in \mathbf{MF} \mid R_\varphi[w] \subseteq
\llbracket \varphi \rrbracket_{\mathcal{M}_F}\}$. -/
def fmtToClosure (M : FMTModel K W) : ClosureModel K W where
  nonempty := M.nonempty
  gen w := {φ : Formula K | (M.rel φ).succ w ⊆ M.truthSet φ}
  cl := idClosure
  val := M.val

lemma fmtToClosure_def (M : FMTModel K W) :
    fmtToClosure M =
      { nonempty := M.nonempty, gen := fun w ↦ {φ : Formula K | (M.rel φ).succ w ⊆ M.truthSet φ}
        cl := idClosure, val := M.val } := by rfl

theorem mem_fmtToClosure_gen_iff_subset {M : FMTModel K W} {w : W} {φ : Formula K} :
    φ ∈ (fmtToClosure M).gen w ↔ (M.rel φ).succ w ⊆ M.truthSet φ := by rfl

/-- Pointwise characterization of $G^{f_F}(w)$: $\varphi \in G^{f_F}(w)$ iff every
$R_\varphi$-successor of $w$ satisfies $\varphi$ in $\mathcal{M}_F$. -/
@[simp, grind =] theorem mem_fmtToClosure_gen_iff {M : FMTModel K W} {w : W} {φ : Formula K} :
    φ ∈ (fmtToClosure M).gen w ↔ ∀ v : W, (w, v) ∈ M.rel φ → M.Satisfies v φ := by
  rw [mem_fmtToClosure_gen_iff_subset, Set.subset_def]; simp
@[simp, grind =] theorem fmtToClosure_cl (M : FMTModel K W) :
    (fmtToClosure M).cl = idClosure := by rfl
@[simp, grind =] theorem fmtToClosure_val (M : FMTModel K W) :
    (fmtToClosure M).val = M.val := by rfl

/-- The translation $f_F$ (`fmtToClosure`) preserves satisfaction at every world for every modal
formula. -/
theorem fmtToClosure_satisfies_iff (M : FMTModel K W) (w : W) (φ : Formula K) :
    M.Satisfies w φ ↔ (fmtToClosure M).Satisfies w φ := by
  induction φ with
  | var p | top | box _ => simp
  | neg ψ ih => simp [ih]
  | imp ψ χ ih₁ ih₂ => simp [ih₁, ih₂]

@[simp, grind =] theorem fmtToClosure_truthSet (M : FMTModel K W) (φ : Formula K) :
    (fmtToClosure M).truthSet φ = M.truthSet φ := by
  ext w
  simp [ClosureModel.mem_truthSet_iff, FMTModel.mem_truthSet_iff, fmtToClosure_satisfies_iff]

theorem fmtToClosure_valid_iff (M : FMTModel K W) (φ : Formula K) :
    (fmtToClosure M).Valid φ ↔ M.Valid φ := by
  simp [ClosureModel.valid_iff, FMTModel.valid_iff, fmtToClosure_satisfies_iff]

/-- Every closure model $f_F(\mathcal{M}_F)$ produced by `fmtToClosure` satisfies the model-based
generalization property $(\mathsf{G}_{\mathcal{M}})$. -/
theorem fmtToClosure_satisfiesModelG (M : FMTModel K W) :
    (fmtToClosure M).SatisfiesModelG := by
  rw [ClosureModel.satisfiesModelG_iff]
  intro w φ hvalid
  have hMvalid : M.Valid φ := (fmtToClosure_valid_iff M φ).mp hvalid
  have htruthUniv : M.truthSet φ = Set.univ := FMTModel.valid_iff_truthSet_eq_univ.mp hMvalid
  rw [fmtToClosure_cl, idClosure_apply, mem_fmtToClosure_gen_iff_subset, htruthUniv]
  exact Set.subset_univ _

/-- Translation $g_F : \mathbf{CM} \to \mathbf{FM}$ mapping a closure model
$\mathcal{M} = (W, G, \mathrm{cl}, V)$ to the FMT model $(W, \{R_\varphi^{g_F}\}_{\varphi \in
\mathbf{MF}}, V)$ with $w R_\varphi^{g_F} v \iff \varphi \notin \mathrm{cl}(G(w)) \land
\mathcal{M}, v \not\models \varphi$. -/
def closureToFMT (M : ClosureModel K W) : FMTModel K W where
  nonempty := M.nonempty
  rel φ := {p : W × W | φ ∉ M.cl (M.gen p.1) ∧ ¬ M.Satisfies p.2 φ}
  val := M.val

lemma closureToFMT_def (M : ClosureModel K W) :
    closureToFMT M =
      { nonempty := M.nonempty
        rel := fun φ ↦ {p : W × W | φ ∉ M.cl (M.gen p.1) ∧ ¬ M.Satisfies p.2 φ}
        val := M.val } := by rfl

@[simp, grind =]
theorem mem_closureToFMT_rel_iff {M : ClosureModel K W} {φ : Formula K} {w v : W} :
    (w, v) ∈ (closureToFMT M).rel φ ↔ φ ∉ M.cl (M.gen w) ∧ ¬ M.Satisfies v φ := by rfl

@[simp, grind =] theorem closureToFMT_val (M : ClosureModel K W) :
    (closureToFMT M).val = M.val := by rfl

/-- Piecewise successor-set characterization of $R_\varphi^{g_F}[w]$: equal to
$W \setminus \llbracket \varphi \rrbracket_{\mathcal{M}}$ if $\varphi \notin \mathrm{cl}(G(w))$,
and $\emptyset$ otherwise. -/
theorem closureToFMT_rel_succ (M : ClosureModel K W) (φ : Formula K) (w : W)
    [Decidable (φ ∈ M.cl (M.gen w))] :
    ((closureToFMT M).rel φ).succ w =
      if φ ∉ M.cl (M.gen w) then Set.univ \ M.truthSet φ else ∅ := by
  split_ifs with h <;> ext v <;> simp [h]

/-- For every closure model satisfying $(\mathsf{G}_{\mathcal{M}})$, the translation $g_F$
(`closureToFMT`) preserves satisfaction at every world for every modal formula. -/
theorem closureToFMT_satisfies_iff {M : ClosureModel K W} (hG : M.SatisfiesModelG) (w : W)
    (φ : Formula K) :
    M.Satisfies w φ ↔ (closureToFMT M).Satisfies w φ := by
  induction φ generalizing w with
  | var p | top => simp
  | neg ψ ih => simp [ih w]
  | imp ψ χ ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | box ψ ih =>
    rw [ClosureModel.satisfies_box, FMTModel.satisfies_box]
    constructor
    · intro hψ v hrel
      exact False.elim ((mem_closureToFMT_rel_iff.mp hrel).1 hψ)
    · intro hbox
      by_contra hnotmem
      have hnotValid : ¬ M.Valid ψ := fun hval ↦
        hnotmem (ClosureModel.satisfiesModelG_iff.mp hG w ψ hval)
      rw [ClosureModel.valid_iff] at hnotValid
      push Not at hnotValid
      rcases hnotValid with ⟨v, hv⟩
      exact hv ((ih v).mpr (hbox v (mem_closureToFMT_rel_iff.mpr ⟨hnotmem, hv⟩)))

theorem closureToFMT_truthSet {M : ClosureModel K W} (hG : M.SatisfiesModelG) (φ : Formula K) :
    (closureToFMT M).truthSet φ = M.truthSet φ := by
  ext w
  simp [FMTModel.mem_truthSet_iff, ClosureModel.mem_truthSet_iff, closureToFMT_satisfies_iff hG]

theorem closureToFMT_valid_iff {M : ClosureModel K W} (hG : M.SatisfiesModelG) (φ : Formula K) :
    (closureToFMT M).Valid φ ↔ M.Valid φ := by
  simp [FMTModel.valid_iff, ClosureModel.valid_iff, closureToFMT_satisfies_iff hG]

/-- Representation theorem between FMT models $\mathbf{FM}$ and closure models
$\mathbf{CM}_{\mathsf{G}}$ satisfying $(\mathsf{G}_{\mathcal{M}})$: `fmtToClosure` ($f_F$) maps
every FMT model to a truth-preserving closure model satisfying `SatisfiesModelG`, and
`closureToFMT` ($g_F$) maps every closure model satisfying `SatisfiesModelG` to a truth-preserving
FMT model. -/
theorem fmt_closure_representation :
    (∀ M_F : FMTModel K W,
      (fmtToClosure M_F).SatisfiesModelG ∧
        ∀ (w : W) (φ : Formula K), M_F.Satisfies w φ ↔ (fmtToClosure M_F).Satisfies w φ) ∧
    (∀ M : ClosureModel K W, M.SatisfiesModelG →
      ∀ (w : W) (φ : Formula K), M.Satisfies w φ ↔ (closureToFMT M).Satisfies w φ) :=
  ⟨fun M_F ↦ ⟨fmtToClosure_satisfiesModelG M_F, fmtToClosure_satisfies_iff M_F⟩,
    fun _ hG ↦ closureToFMT_satisfies_iff hG⟩

end FMTRepresentation

/-- Equivalence of modal logics $\mathsf{Log}(\mathbf{FM}) =
\mathsf{Log}(\mathbf{CM}_{\mathsf{G}})$ across any world universe `Type w`, proved directly from
the truth-preserving representations $f_F$ and $g_F$. -/
theorem logicOfFMTModelsUniv_eq_logicOfClosureModelsUniv_GM {K : Type u} :
    logicOfFMTModelsUniv.{u, w} (K := K) =
      logicOfClosureModelsUniv.{u, w} (K := K) {.GM} := by
  ext φ
  simp only [mem_logicOfFMTModelsUniv_iff, mem_logicOfClosureModelsUniv_iff,
    FMTModel.valid_iff, ClosureModel.valid_iff]
  constructor
  · intro hFM W M hCond w
    have hG : M.SatisfiesModelG := by
      simpa using ClosureModel.satisfiesAllCond_iff.mp hCond .GM rfl
    exact (fmt_closure_representation.2 M hG w φ).mpr (hFM W (closureToFMT M) w)
  · intro hCM W M_F w
    have ⟨hG, hpres⟩ := fmt_closure_representation.1 M_F
    have hCond : (fmtToClosure M_F).SatisfiesAllCond {.GM} := by
      rw [ClosureModel.satisfiesAllCond_iff]
      rintro _ rfl
      exact (ClosureModel.satisfiesCond_GM _).mpr hG
    exact (hpres w φ).mpr (hCM W (fmtToClosure M_F) hCond w)

/-- Equivalence of modal logics $\mathsf{Log}(\mathbf{FM}) =
\mathsf{Log}(\mathbf{CM}_{\mathsf{G}})$ in the formula universe `Type u`. -/
theorem logicOfFMTModels_eq_logicOfClosureModels_GM {K : Type u} :
    logicOfFMTModels (K := K) = logicOfClosureModels (K := K) {.GM} :=
  logicOfFMTModelsUniv_eq_logicOfClosureModelsUniv_GM.{u, u}

end Papers.arxiv_2610_01433
