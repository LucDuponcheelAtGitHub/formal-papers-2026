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

public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2610_01433.Canonical

import Mathlib.Data.Fintype.EquivFin

/-!
# Kripke Representability and Truth-Preserving Translations with Kripke Semantics

This module formalizes Subsection 4.3 (`main.tex:840-1081`) of Yuki Nishimura, *Closure Semantics
for Weak Modal Logics: Completeness and Representations* (`arXiv:2610.01433v2`), under standard
Lean axioms.

Ordinary relational Kripke frames and models are defined on `SetRel W W` and bridged to
`ModalFormula`. Kripke representability $\mathsf{(KRep)}$ is characterized via truth-set
intersections, separating worlds, and fixed points of $C_{\mathcal{M}}$, separated strictly from
$(\mathsf{G}_{\mathcal{M}}) + \mathsf{(K)}$ by a cofinite countermodel on $\mathbb{N}$, and shown
to admit mutual truth-preserving translations $f_K$ and $g_K$ with Kripke models, yielding
$\mathsf{Log}(\mathbf{KM}) = \mathsf{Log}(\mathbf{CM}_{\mathsf{KRep}}) =
\mathsf{Log}(\mathbf{CM}_{\mathsf{GK}}) = \mathbf{K} =
\mathsf{Log}(\mathbf{CM}_{\mathsf{EMCN}})$.

## Main declarations

- `KripkeFrame`, `KripkeModel`, `KripkeModel.Satisfies`,
  `KripkeModel.satisfies_iff_toModalFormula`, `KripkeModel.truthSet_eq_toModalFormula`,
  `logicOfKripkeModels`: Kripke semantics and `ModalFormula` bridge.
- `ClosureModel.SatisfiesKRep`, `ClosureModel.satisfiesKRep_iff_exists_sep`,
  `ClosureModel.modelConseq`, `ClosureModel.satisfiesKRep_iff_cl_eq_modelConseq`,
  `KripkeModel.succFormulas_eq_modelConseq`, `logicOfKRepModels`,
  `ClosureModel.SatisfiesKRep.satisfiesModelG_and_satisfiesK`: Kripke representability and
  $\mathsf{(KRep)} \implies (\mathsf{G}_{\mathcal{M}}) \land \mathsf{(K)}$.
- `cofiniteEval`, `cofiniteClosureModel`, `cofiniteCounterValOption`, `cofiniteCounterVal`,
  `gk_not_implies_krep`: cofinite counterexample $(\mathsf{G}_{\mathcal{M}}) \land \mathsf{(K)}
  \not\implies \mathsf{(KRep)}$.
- `kripkeToClosure`, `closureToKripke`, `kripke_closure_representation`,
  `canonicalModel_GK_satisfiesKRep`, `kripke_closure_equivalence`, `logicK_eq_logic_EMCN`,
  `logicOfKRepModels_eq_logicOfClosureModels_EMCN`: translations $f_K, g_K$ and logical
  equivalences.

## Source correspondence

- Subsection 4.3 (`\label{subsec:closure-and-Kripke}`, `main.tex:840-1081`):
  - Definition 4.21 (`\label{def:Kripke-model}`, `main.tex:848-857`): `KripkeFrame`, `KripkeModel`,
    `KripkeModel.Satisfies`, `logicOfKripkeModels`.
  - Definition 4.22 (`\label{def:KRep}`, `main.tex:863-898`): `ClosureModel.SatisfiesKRep`,
    `ClosureModel.satisfiesKRep_iff_exists_sep`, `ClosureModel.modelConseq`,
    `ClosureModel.satisfiesKRep_iff_cl_eq_modelConseq`, `KripkeModel.succFormulas_eq_modelConseq`,
    `logicOfKRepModels`.
  - Lemma 4.23 (`\label{lem:KRep-implies-GK}`, `main.tex:902-928`):
    `ClosureModel.SatisfiesKRep.satisfiesModelG_and_satisfiesK`.
  - Example 4.24 (`\label{ex:GK-not-KRep}`, `main.tex:932-966`): `cofiniteEval`,
    `cofiniteClosureModel`, `cofiniteCounterValOption_not_satisfiesKRep`, `gk_not_implies_krep`.
  - Definitions 4.25 & 4.28, Lemmas 4.26, 4.27 & 4.29, Theorem 4.30
    (`\label{def:Kripke-to-closure-function}`,
    `main.tex:974-1057`): `kripkeToClosure`, `kripkeToClosure_satisfies_iff`,
    `kripkeToClosure_satisfiesKRep`, `closureToKripke`, `closureToKripke_rel_succ`,
    `closureToKripke_satisfies_iff`, `kripke_closure_representation`.
  - Corollary 4.31 & Remark (`\label{thm:Kripke-closure-equivalence}`, `main.tex:1059-1078`):
    `canonicalModel_GK_satisfiesKRep`, `kripke_closure_equivalence`, `logicK_eq_logic_EMCN`,
    `logicOfKRepModels_eq_logicOfClosureModels_EMCN`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_01433

universe u w

/-! ### Kripke Frames, Kripke Models, and `ModalFormula` Interoperability -/

/-- A relational Kripke frame $\mathcal{F}_K = (W, R)$ on a nonempty world type `W` with
accessibility relation `rel : SetRel W W`. -/
@[ext]
structure KripkeFrame (W : Type w) where
  /-- The carrier $W$ of possible worlds is nonempty. -/
  [nonempty : Nonempty W]
  /-- Binary accessibility relation $R \subseteq W \times W$. -/
  rel : SetRel W W

/-- A relational Kripke model $\mathcal{M}_K = (W, R, V)$ extending a Kripke frame with an atomic
valuation `val : K → Set W`. -/
@[ext]
structure KripkeModel (K : Type u) (W : Type w) extends KripkeFrame W where
  /-- Valuation $V : \mathbf{Prop} \to \mathcal{P}(W)$. -/
  val : K → Set W

namespace KripkeModel

variable {K : Type u} {W : Type w}

/-- Satisfaction relation $\mathcal{M}_K, w \models \varphi$ in a Kripke model. -/
def Satisfies (M : KripkeModel K W) (w : W) : Formula K → Prop
  | .var p => w ∈ M.val p
  | .top => True
  | .neg φ => ¬ Satisfies M w φ
  | .imp φ ψ => Satisfies M w φ → Satisfies M w ψ
  | .box φ => ∀ v : W, (w, v) ∈ M.rel → Satisfies M v φ

lemma satisfies_def (M : KripkeModel K W) (w : W) (φ : Formula K) :
    M.Satisfies w φ = match φ with
      | .var p => w ∈ M.val p | .top => True | .neg ψ => ¬ M.Satisfies w ψ
      | .imp ψ χ => M.Satisfies w ψ → M.Satisfies w χ
      | .box ψ => ∀ v : W, (w, v) ∈ M.rel → M.Satisfies v ψ := by
  cases φ <;> rfl

theorem satisfies_var (M : KripkeModel K W) (w : W) (p : K) :
    M.Satisfies w (.var p) ↔ w ∈ M.val p := by rfl
theorem satisfies_top (M : KripkeModel K W) (w : W) : M.Satisfies w .top := trivial
theorem satisfies_neg (M : KripkeModel K W) (w : W) (φ : Formula K) :
    M.Satisfies w φ.neg ↔ ¬ M.Satisfies w φ := by rfl
theorem satisfies_imp (M : KripkeModel K W) (w : W) (φ ψ : Formula K) :
    M.Satisfies w (φ.imp ψ) ↔ (M.Satisfies w φ → M.Satisfies w ψ) := by rfl
theorem satisfies_box (M : KripkeModel K W) (w : W) (φ : Formula K) :
    M.Satisfies w φ.box ↔ ∀ v : W, (w, v) ∈ M.rel → M.Satisfies v φ := by rfl

/-- Compatibility of `KripkeModel.Satisfies` with `ModalFormula.Satisfies` under
`Formula.toModalFormula`. -/
@[simp]
theorem satisfies_iff_toModalFormula (M : KripkeModel K W) (w : W) (φ : Formula K) :
    M.Satisfies w φ ↔ φ.toModalFormula.Satisfies M.rel M.val w := by
  induction φ generalizing w with
  | var p => rw [satisfies_var, Formula.toModalFormula_var, ModalFormula.satisfies_var]
  | top =>
      simp only [Formula.toModalFormula_top, ModalFormula.satisfies_top, iff_true]
      exact satisfies_top M w
  | neg ψ ih => rw [satisfies_neg, Formula.toModalFormula_neg, ModalFormula.satisfies_neg, ih]
  | imp ψ χ ih₁ ih₂ =>
      classical
      rw [satisfies_imp, Formula.toModalFormula_imp, ModalFormula.satisfies_or,
        ModalFormula.satisfies_neg, ih₁, ih₂, imp_iff_not_or]
  | box ψ ih =>
      rw [satisfies_box, Formula.toModalFormula_box, ModalFormula.satisfies_box]
      exact forall₂_congr fun v _ ↦ ih v

/-- Set satisfaction $\mathcal{M}_K, w \models \Gamma$ in a Kripke model. -/
def SatisfiesSet (M : KripkeModel K W) (w : W) (Γ : Set (Formula K)) : Prop :=
  ∀ γ ∈ Γ, M.Satisfies w γ

lemma satisfiesSet_def (M : KripkeModel K W) (w : W) (Γ : Set (Formula K)) :
    M.SatisfiesSet w Γ = ∀ γ ∈ Γ, M.Satisfies w γ := by rfl
@[simp, grind =] theorem satisfiesSet_iff {M : KripkeModel K W} {w : W} {Γ : Set (Formula K)} :
    M.SatisfiesSet w Γ ↔ ∀ γ ∈ Γ, M.Satisfies w γ := by rfl

/-- Truth set $\llbracket \varphi \rrbracket_{\mathcal{M}_K} = \{w \in W \mid \mathcal{M}_K, w
\models \varphi\}$ in a Kripke model. -/
def truthSet (M : KripkeModel K W) (φ : Formula K) : Set W := {w : W | M.Satisfies w φ}

lemma truthSet_def (M : KripkeModel K W) (φ : Formula K) :
    M.truthSet φ = {w : W | M.Satisfies w φ} := by rfl
@[simp, grind =] theorem mem_truthSet_iff {M : KripkeModel K W} {φ : Formula K} {w : W} :
    w ∈ M.truthSet φ ↔ M.Satisfies w φ := by rfl

/-- Compatibility of `KripkeModel.truthSet` with `ModalFormula.truthSet` under
`Formula.toModalFormula`. -/
theorem truthSet_eq_toModalFormula (M : KripkeModel K W) (φ : Formula K) :
    M.truthSet φ = φ.toModalFormula.truthSet M.rel M.val := by
  ext w; rw [mem_truthSet_iff, satisfies_iff_toModalFormula, ModalFormula.satisfies_iff]

/-- Validity $\mathcal{M}_K \models \varphi$ in a Kripke model. -/
def Valid (M : KripkeModel K W) (φ : Formula K) : Prop := ∀ w : W, M.Satisfies w φ

lemma valid_def (M : KripkeModel K W) (φ : Formula K) :
    M.Valid φ = ∀ w : W, M.Satisfies w φ := by rfl
@[simp, grind =] theorem valid_iff {M : KripkeModel K W} {φ : Formula K} :
    M.Valid φ ↔ ∀ w : W, M.Satisfies w φ := by rfl

/-- The logic $\mathsf{Log}(\mathcal{M}_K) = \{\varphi \in \mathbf{MF} \mid \mathcal{M}_K \models
\varphi\}$ of a Kripke model. -/
def logic (M : KripkeModel K W) : Set (Formula K) := {φ : Formula K | M.Valid φ}

lemma logic_def (M : KripkeModel K W) : M.logic = {φ : Formula K | M.Valid φ} := by rfl
@[simp, grind =] theorem mem_logic_iff {M : KripkeModel K W} {φ : Formula K} :
    φ ∈ M.logic ↔ M.Valid φ := by rfl

/-- Set of formulas $H(w) = \{\varphi \in \mathbf{MF} \mid R[w] \subseteq
\llbracket \varphi \rrbracket_{\mathcal{M}_K}\}$ true at all $R$-successors of $w$. -/
def succFormulas (M : KripkeModel K W) (w : W) : Set (Formula K) :=
  {φ : Formula K | M.rel.succ w ⊆ M.truthSet φ}

lemma succFormulas_def (M : KripkeModel K W) (w : W) :
    M.succFormulas w = {φ : Formula K | M.rel.succ w ⊆ M.truthSet φ} := by rfl
@[simp, grind =] theorem mem_succFormulas_iff {M : KripkeModel K W} {w : W} {φ : Formula K} :
    φ ∈ M.succFormulas w ↔ M.rel.succ w ⊆ M.truthSet φ := by rfl

/-- Model-relative semantic consequence operator $C_{\mathcal{M}_K}(\Gamma)$ in a Kripke model. -/
def modelConseq (M : KripkeModel K W) (Γ : Set (Formula K)) : Set (Formula K) :=
  {φ : Formula K | ∀ v : W, M.SatisfiesSet v Γ → M.Satisfies v φ}

lemma modelConseq_def (M : KripkeModel K W) (Γ : Set (Formula K)) :
    M.modelConseq Γ = {φ : Formula K | ∀ v : W, M.SatisfiesSet v Γ → M.Satisfies v φ} := by rfl
@[simp, grind =] theorem mem_modelConseq_iff {M : KripkeModel K W} {Γ : Set (Formula K)}
    {φ : Formula K} :
    φ ∈ M.modelConseq Γ ↔ ∀ v : W, M.SatisfiesSet v Γ → M.Satisfies v φ := by rfl

/-- Every successor-formula set $H(w) = \{\varphi \mid R[w] \subseteq \llbracket \varphi
\rrbracket_{\mathcal{M}_K}\}$ is a fixed point of $C_{\mathcal{M}_K}$. -/
theorem succFormulas_eq_modelConseq (M : KripkeModel K W) (w : W) :
    M.succFormulas w = M.modelConseq (M.succFormulas w) := by
  ext φ
  rw [mem_succFormulas_iff, mem_modelConseq_iff]
  refine ⟨fun hφ v hv ↦ (satisfiesSet_iff.mp hv) φ (mem_succFormulas_iff.mpr hφ), ?_⟩
  intro hconseq v hv
  exact mem_truthSet_iff.mpr
    (hconseq v (satisfiesSet_iff.mpr fun ψ hψ ↦
      mem_truthSet_iff.mp ((mem_succFormulas_iff.mp hψ) hv)))

end KripkeModel

/-- The logic $\mathsf{Log}(\mathbf{KM})$ of all Kripke models with worlds in `Type w`. -/
def logicOfKripkeModelsUniv {K : Type u} : Set (Formula K) :=
  {φ : Formula K | ∀ (W : Type w) (M : KripkeModel K W), M.Valid φ}

lemma logicOfKripkeModelsUniv_def {K : Type u} :
    logicOfKripkeModelsUniv.{u, w} (K := K) =
      {φ : Formula K | ∀ (W : Type w) (M : KripkeModel K W), M.Valid φ} := by rfl
@[simp, grind =] theorem mem_logicOfKripkeModelsUniv_iff {K : Type u} {φ : Formula K} :
    φ ∈ logicOfKripkeModelsUniv.{u, w} ↔
      ∀ (W : Type w) (M : KripkeModel K W), M.Valid φ := by rfl

/-- The logic $\mathsf{Log}(\mathbf{KM})$ of all Kripke models in the formula universe `Type u`. -/
abbrev logicOfKripkeModels {K : Type u} : Set (Formula K) := logicOfKripkeModelsUniv.{u, u}

/-! ### Kripke Representability $\mathsf{(KRep)}$ and Implication to $(\mathsf{G}_{\mathcal{M}})$
and $\mathsf{(K)}$ -/

namespace ClosureModel

variable {K : Type u} {W : Type w}

/-- Kripke representability $\mathsf{(KRep)}$ of a closure model $\mathcal{M}$: for all $w \in W$
and $\varphi \in \mathbf{MF}$, $\varphi \in \mathrm{cl}(G(w)) \iff \bigcap_{\psi \in
\mathrm{cl}(G(w))} \llbracket \psi \rrbracket_{\mathcal{M}} \subseteq
\llbracket \varphi \rrbracket_{\mathcal{M}}$. -/
def SatisfiesKRep (M : ClosureModel K W) : Prop :=
  ∀ (w : W) (φ : Formula K),
    φ ∈ M.cl (M.gen w) ↔ (⋂ ψ ∈ M.cl (M.gen w), M.truthSet ψ) ⊆ M.truthSet φ

lemma satisfiesKRep_def (M : ClosureModel K W) :
    M.SatisfiesKRep =
      ∀ (w : W) (φ : Formula K),
        φ ∈ M.cl (M.gen w) ↔ (⋂ ψ ∈ M.cl (M.gen w), M.truthSet ψ) ⊆ M.truthSet φ := by rfl
@[simp, grind =] theorem satisfiesKRep_iff {M : ClosureModel K W} :
    M.SatisfiesKRep ↔
      ∀ (w : W) (φ : Formula K),
        φ ∈ M.cl (M.gen w) ↔ (⋂ ψ ∈ M.cl (M.gen w), M.truthSet ψ) ⊆ M.truthSet φ := by rfl

/-- World-separation characterization of $\mathsf{(KRep)}$: every formula outside
$\mathrm{cl}(G(w))$ is falsified at some world satisfying all formulas in $\mathrm{cl}(G(w))$. -/
theorem satisfiesKRep_iff_exists_sep (M : ClosureModel K W) :
    M.SatisfiesKRep ↔
      ∀ (w : W) (φ : Formula K), φ ∉ M.cl (M.gen w) →
        ∃ v : W, (∀ ψ ∈ M.cl (M.gen w), M.Satisfies v ψ) ∧ ¬ M.Satisfies v φ := by
  rw [satisfiesKRep_iff]
  constructor
  · intro h w φ hnot
    rcases Set.not_subset.mp (mt (h w φ).mpr hnot) with ⟨v, hvI, hvnφ⟩
    simp only [Set.mem_iInter, mem_truthSet_iff] at hvI hvnφ
    exact ⟨v, hvI, hvnφ⟩
  · intro hsep w φ
    refine ⟨fun hφ v hv ↦ by simp only [Set.mem_iInter] at hv; exact hv φ hφ, fun hsub ↦ ?_⟩
    by_contra hnot
    rcases hsep w φ hnot with ⟨v, hall, hnv⟩
    have hvI : v ∈ ⋂ ψ ∈ M.cl (M.gen w), M.truthSet ψ := by
      simp only [Set.mem_iInter, mem_truthSet_iff]; exact hall
    exact hnv (mem_truthSet_iff.mp (hsub hvI))

/-- Model-relative consequence operator $C_{\mathcal{M}}(\Gamma) = \{\varphi \in \mathbf{MF} \mid
\forall v \in W,\; \mathcal{M}, v \models \Gamma \implies \mathcal{M}, v \models \varphi\}$. -/
def modelConseq (M : ClosureModel K W) (Γ : Set (Formula K)) : Set (Formula K) :=
  {φ : Formula K | ∀ v : W, M.SatisfiesSet v Γ → M.Satisfies v φ}

lemma modelConseq_def (M : ClosureModel K W) (Γ : Set (Formula K)) :
    M.modelConseq Γ = {φ : Formula K | ∀ v : W, M.SatisfiesSet v Γ → M.Satisfies v φ} := by rfl
@[simp, grind =] theorem mem_modelConseq_iff {M : ClosureModel K W} {Γ : Set (Formula K)}
    {φ : Formula K} :
    φ ∈ M.modelConseq Γ ↔ ∀ v : W, M.SatisfiesSet v Γ → M.Satisfies v φ := by rfl

/-- Fixed-point characterization of $\mathsf{(KRep)}$ via $C_{\mathcal{M}}$: a closure model
satisfies $\mathsf{(KRep)}$ iff $\mathrm{cl}(G(w)) = C_{\mathcal{M}}(\mathrm{cl}(G(w)))$ for every
$w \in W$. -/
theorem satisfiesKRep_iff_cl_eq_modelConseq (M : ClosureModel K W) :
    M.SatisfiesKRep ↔ ∀ w : W, M.cl (M.gen w) = M.modelConseq (M.cl (M.gen w)) := by
  rw [satisfiesKRep_iff]
  refine forall_congr' fun w ↦ ?_
  rw [Set.ext_iff]
  refine forall_congr' fun φ ↦ iff_congr Iff.rfl ?_
  rw [mem_modelConseq_iff, Set.subset_def]
  exact forall_congr' fun v ↦ by simp only [Set.mem_iInter, mem_truthSet_iff, satisfiesSet_iff]

/-- Every Kripke-representable closure model satisfies $(\mathsf{G}_{\mathcal{M}})$. -/
theorem SatisfiesKRep.satisfiesModelG {M : ClosureModel K W} (h : M.SatisfiesKRep) :
    M.SatisfiesModelG := by
  rw [satisfiesModelG_iff]; intro w φ hval
  rw [(satisfiesKRep_iff.mp h) w φ, valid_iff_truthSet_eq_univ.mp hval]
  exact Set.subset_univ _

/-- Every Kripke-representable closure model satisfies $\mathsf{(K)}$. -/
theorem SatisfiesKRep.satisfiesK {M : ClosureModel K W} (h : M.SatisfiesKRep) :
    M.toClosureFrame.SatisfiesK := by
  rw [ClosureFrame.satisfiesK_iff]; intro w φ ψ hφ himp
  rw [(satisfiesKRep_iff.mp h) w ψ]; intro v hv
  simp only [Set.mem_iInter, mem_truthSet_iff] at hv ⊢
  exact (satisfies_imp M v φ ψ).mp (hv (φ.imp ψ) himp) (hv φ hφ)

/-- Every closure model satisfying $\mathsf{(KRep)}$ satisfies both $(\mathsf{G}_{\mathcal{M}})$
and $\mathsf{(K)}$. -/
theorem SatisfiesKRep.satisfiesModelG_and_satisfiesK {M : ClosureModel K W}
    (h : M.SatisfiesKRep) : M.SatisfiesModelG ∧ M.toClosureFrame.SatisfiesK :=
  ⟨h.satisfiesModelG, h.satisfiesK⟩

end ClosureModel

/-- The logic $\mathsf{Log}(\mathbf{CM}_{\mathsf{KRep}})$ of all Kripke-representable closure
models with worlds in `Type w`. -/
def logicOfKRepModelsUniv {K : Type u} : Set (Formula K) :=
  {φ : Formula K | ∀ (W : Type w) (M : ClosureModel K W), M.SatisfiesKRep → M.Valid φ}

lemma logicOfKRepModelsUniv_def {K : Type u} :
    logicOfKRepModelsUniv.{u, w} (K := K) =
      {φ : Formula K | ∀ (W : Type w) (M : ClosureModel K W), M.SatisfiesKRep → M.Valid φ} := by
  rfl
@[simp, grind =] theorem mem_logicOfKRepModelsUniv_iff {K : Type u} {φ : Formula K} :
    φ ∈ logicOfKRepModelsUniv.{u, w} ↔
      ∀ (W : Type w) (M : ClosureModel K W), M.SatisfiesKRep → M.Valid φ := by rfl

/-- The logic $\mathsf{Log}(\mathbf{CM}_{\mathsf{KRep}})$ of all Kripke-representable closure
models in the formula universe `Type u`. -/
abbrev logicOfKRepModels {K : Type u} : Set (Formula K) := logicOfKRepModelsUniv.{u, u}

/-! ### Cofinite Counterexample Witnessing $(\mathsf{G}_{\mathcal{M}}) \land \mathsf{(K)}
\not\implies \mathsf{(KRep)}$ -/

section CofiniteCounterexample

/-- Well-founded recursive truth-set evaluation on $W = \mathbb{N}$ where $\Box \varphi$ holds
everywhere if $\mathbb{N} \setminus \llbracket \varphi \rrbracket$ is finite and nowhere
otherwise. -/
def cofiniteEval {K : Type u} (V : K → Set ℕ) : Formula K → Set ℕ
  | .var p => V p
  | .top => Set.univ
  | .neg φ => (cofiniteEval V φ)ᶜ
  | .imp φ ψ => (cofiniteEval V φ)ᶜ ∪ cofiniteEval V ψ
  | .box φ => {_n : ℕ | (cofiniteEval V φ)ᶜ.Finite}

@[simp] theorem cofiniteEval_var {K : Type u} (V : K → Set ℕ) (p : K) :
    cofiniteEval V (.var p) = V p := by rfl
@[simp] theorem cofiniteEval_top {K : Type u} (V : K → Set ℕ) :
    cofiniteEval V .top = Set.univ := by rfl
@[simp] theorem cofiniteEval_neg {K : Type u} (V : K → Set ℕ) (φ : Formula K) :
    cofiniteEval V φ.neg = (cofiniteEval V φ)ᶜ := by rfl
@[simp] theorem cofiniteEval_imp {K : Type u} (V : K → Set ℕ) (φ ψ : Formula K) :
    cofiniteEval V (φ.imp ψ) = (cofiniteEval V φ)ᶜ ∪ cofiniteEval V ψ := by rfl

theorem cofiniteEval_box_of_finite {K : Type u} {V : K → Set ℕ} {φ : Formula K}
    (h : (cofiniteEval V φ)ᶜ.Finite) : cofiniteEval V φ.box = Set.univ := by
  ext; change (cofiniteEval V φ)ᶜ.Finite ↔ _; simp [h]

theorem cofiniteEval_box_of_not_finite {K : Type u} {V : K → Set ℕ} {φ : Formula K}
    (h : ¬ (cofiniteEval V φ)ᶜ.Finite) : cofiniteEval V φ.box = ∅ := by
  ext; change (cofiniteEval V φ)ᶜ.Finite ↔ _; simp [h]

/-- Closure model on $W = \mathbb{N}$ with cofinite-truth-set generator and identity closure
operator $\mathrm{id}$. -/
def cofiniteClosureModel {K : Type u} (V : K → Set ℕ) : ClosureModel K ℕ where
  gen _ := {φ : Formula K | (cofiniteEval V φ)ᶜ.Finite}
  cl := idClosure
  val := V

/-- In `cofiniteClosureModel V`, the semantic truth set of every formula $\varphi$ equals
`cofiniteEval V φ`. -/
theorem cofiniteClosureModel_truthSet {K : Type u} (V : K → Set ℕ) (φ : Formula K) :
    (cofiniteClosureModel V).truthSet φ = cofiniteEval V φ := by
  induction φ with
  | var p => simp [cofiniteClosureModel]
  | top => simp
  | neg ψ ih => rw [ClosureModel.truthSet_neg, ih, cofiniteEval_neg]
  | imp ψ χ ih₁ ih₂ => rw [ClosureModel.truthSet_imp, ih₁, ih₂, cofiniteEval_imp]
  | box ψ _ =>
      ext w
      rw [ClosureModel.mem_truthSet_iff, ClosureModel.satisfies_box]
      by_cases hfin : (cofiniteEval V ψ)ᶜ.Finite
      · rw [cofiniteEval_box_of_finite hfin]; simp [cofiniteClosureModel, hfin]
      · rw [cofiniteEval_box_of_not_finite hfin]; simp [cofiniteClosureModel, hfin]

/-- Exact self-referential generator identity $G(w) = \{\varphi \mid (\mathbb{N} \setminus
\llbracket \varphi \rrbracket_{\mathcal{M}})\text{ is finite}\}$ for `cofiniteClosureModel V`. -/
theorem cofiniteClosureModel_gen_eq {K : Type u} (V : K → Set ℕ) (w : ℕ) :
    (cofiniteClosureModel V).gen w =
      {φ : Formula K | (Set.univ \ (cofiniteClosureModel V).truthSet φ).Finite} := by
  ext φ
  change (cofiniteEval V φ)ᶜ.Finite ↔
    (Set.univ \ (cofiniteClosureModel V).truthSet φ).Finite
  rw [cofiniteClosureModel_truthSet V φ, Set.compl_eq_univ_sdiff]

/-- `cofiniteClosureModel V` satisfies $(\mathsf{G}_{\mathcal{M}})$ for every valuation `V`. -/
theorem cofiniteClosureModel_satisfiesModelG {K : Type u} (V : K → Set ℕ) :
    (cofiniteClosureModel V).SatisfiesModelG := by
  rw [ClosureModel.satisfiesModelG_iff]; intro w φ hval
  have huniv : cofiniteEval V φ = Set.univ := by
    rw [← cofiniteClosureModel_truthSet]; exact ClosureModel.valid_iff_truthSet_eq_univ.mp hval
  simp [cofiniteClosureModel, huniv]

/-- `cofiniteClosureModel V` satisfies $\mathsf{(K)}$ for every valuation `V`. -/
theorem cofiniteClosureModel_satisfiesK {K : Type u} (V : K → Set ℕ) :
    (cofiniteClosureModel V).toClosureFrame.SatisfiesK := by
  rw [ClosureFrame.satisfiesK_iff]; intro w φ ψ hφ himp
  simp only [cofiniteClosureModel, idClosure_apply, Set.mem_ofPred, cofiniteEval_imp] at hφ himp ⊢
  refine (hφ.union himp).subset fun n hn ↦ ?_
  by_cases hnφ : n ∈ cofiniteEval V φ
  · exact Or.inr fun hunion ↦ hn (hunion.resolve_left (not_not.mpr hnφ))
  · exact Or.inl hnφ

private lemma not_finite_compl_even : ¬ ({n : ℕ | Even n}ᶜ).Finite := by
  intro hfin
  let f : ℕ → ℕ := fun k ↦ 2 * k + 1
  have hinj : Set.InjOn f (f ⁻¹' {n : ℕ | Even n}ᶜ) := fun a _ b _ h ↦ by dsimp [f] at h; omega
  have hpre : f ⁻¹' {n : ℕ | Even n}ᶜ = Set.univ := by
    ext k
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred, Set.mem_univ, iff_true, f]
    rintro ⟨r, hr⟩; omega
  exact Set.infinite_univ (hpre ▸ hfin.preimage hinj)

private lemma cofiniteClosureModel_not_satisfiesKRep_of_sep {K : Type u} {V : K → Set ℕ}
    (q : K) (p : ℕ → K) (hq : V q = {n : ℕ | Even n}) (hp : ∀ n : ℕ, V (p n) = {n}ᶜ) :
    ¬ (cofiniteClosureModel V).SatisfiesKRep := by
  intro hKRep
  have hp_mem : ∀ n : ℕ, Formula.var (p n) ∈
      (cofiniteClosureModel V).cl ((cofiniteClosureModel V).gen 0) :=
    fun n ↦ by simp [cofiniteClosureModel, hp n]
  have hsub : (⋂ ψ ∈ (cofiniteClosureModel V).cl ((cofiniteClosureModel V).gen 0),
      (cofiniteClosureModel V).truthSet ψ) ⊆ (cofiniteClosureModel V).truthSet (.var q) := by
    intro m hm; simp only [Set.mem_iInter] at hm
    have hm_val : m ∈ V (p m) := by
      simpa [cofiniteClosureModel] using hm (Formula.var (p m)) (hp_mem m)
    rw [hp m] at hm_val
    exact False.elim (hm_val rfl)
  have hq_mem := ((ClosureModel.satisfiesKRep_iff.mp hKRep) 0 (.var q)).mpr hsub
  simp only [cofiniteClosureModel, idClosure_apply, Set.mem_ofPred, cofiniteEval_var, hq] at hq_mem
  exact not_finite_compl_even hq_mem

/-- Concrete valuation on `Option ℕ` mapping `none` ($q$) to the even numbers and `some n` ($p_n$)
to $\mathbb{N} \setminus \{n\}$. -/
def cofiniteCounterValOption : Option ℕ → Set ℕ
  | none => {n : ℕ | Even n}
  | some n => {n}ᶜ

/-- On `Option ℕ`, `cofiniteClosureModel cofiniteCounterValOption` fails $\mathsf{(KRep)}$. -/
theorem cofiniteCounterValOption_not_satisfiesKRep :
    ¬ (cofiniteClosureModel cofiniteCounterValOption).SatisfiesKRep :=
  cofiniteClosureModel_not_satisfiesKRep_of_sep none some rfl fun _ ↦ rfl

/-- Valuation on an arbitrary infinite variable type `K` embedding $q$ at `natEmbedding K 0` and
$p_n$ at `natEmbedding K (n + 1)`. -/
def cofiniteCounterVal (K : Type u) [Infinite K] (k : K) : Set ℕ :=
  {m : ℕ |
    (k = Infinite.natEmbedding K 0 ∧ Even m) ∨
      (k ≠ Infinite.natEmbedding K 0 ∧ k ≠ Infinite.natEmbedding K (m + 1))}

/-- Over any infinite propositional variable type `K`, $(\mathsf{G}_{\mathcal{M}})$ and
$\mathsf{(K)}$ do not jointly imply $\mathsf{(KRep)}$. -/
theorem gk_not_implies_krep (K : Type u) [Infinite K] :
    (cofiniteClosureModel (cofiniteCounterVal K)).SatisfiesModelG ∧
      (cofiniteClosureModel (cofiniteCounterVal K)).toClosureFrame.SatisfiesK ∧
      ¬ (cofiniteClosureModel (cofiniteCounterVal K)).SatisfiesKRep := by
  refine ⟨cofiniteClosureModel_satisfiesModelG _, cofiniteClosureModel_satisfiesK _, ?_⟩
  let e := Infinite.natEmbedding K
  refine cofiniteClosureModel_not_satisfiesKRep_of_sep (e 0) (fun n ↦ e (n + 1)) ?_ ?_
  · ext m; simp [cofiniteCounterVal, e]
  · intro n; ext m
    have hne0 : e (n + 1) ≠ e 0 := fun h ↦ by have := e.injective h; omega
    have hiff : e (n + 1) = e (m + 1) ↔ m = n :=
      ⟨fun h ↦ by have := e.injective h; omega, fun h ↦ h ▸ rfl⟩
    simp only [cofiniteCounterVal, Set.mem_ofPred, Set.mem_compl_iff, Set.mem_singleton_iff, e,
      hne0, false_and, not_false_eq_true, true_and, false_or, ne_eq, hiff]

end CofiniteCounterexample

/-! ### Truth-Preserving Translations $f_K$ and $g_K$ and Logical Equivalence -/

/-- Translation $f_K : \mathbf{KM} \to \mathbf{CM}_{\mathsf{KRep}}$ mapping a Kripke model
$\mathcal{M}_K = (W, R, V)$ to $(W, G^{f_K}, \mathrm{id}, V)$ with
$G^{f_K}(w) = \{\varphi \in \mathbf{MF} \mid R[w] \subseteq \llbracket \varphi
\rrbracket_{\mathcal{M}_K}\}$. -/
def kripkeToClosure {K : Type u} {W : Type w} (M : KripkeModel K W) : ClosureModel K W where
  nonempty := M.nonempty
  gen := M.succFormulas
  cl := idClosure
  val := M.val

lemma kripkeToClosure_def {K : Type u} {W : Type w} (M : KripkeModel K W) :
    kripkeToClosure M =
      { nonempty := M.nonempty, gen := M.succFormulas, cl := idClosure, val := M.val } := by rfl

theorem kripkeToClosure_gen {K : Type u} {W : Type w} (M : KripkeModel K W) :
    (kripkeToClosure M).gen = M.succFormulas := by rfl
theorem kripkeToClosure_cl {K : Type u} {W : Type w} (M : KripkeModel K W) :
    (kripkeToClosure M).cl = idClosure := by rfl
@[simp] theorem kripkeToClosure_val {K : Type u} {W : Type w} (M : KripkeModel K W) :
    (kripkeToClosure M).val = M.val := by rfl

theorem mem_kripkeToClosure_gen_iff {K : Type u} {W : Type w} {M : KripkeModel K W} {w : W}
    {φ : Formula K} :
    φ ∈ (kripkeToClosure M).gen w ↔ ∀ v : W, (w, v) ∈ M.rel → M.Satisfies v φ := by
  rw [kripkeToClosure_gen, KripkeModel.mem_succFormulas_iff, Set.subset_def]
  simp only [SetRel.mem_succ_iff, KripkeModel.mem_truthSet_iff]

/-- $f_K$ preserves satisfaction of every modal formula at every world. -/
theorem kripkeToClosure_satisfies_iff {K : Type u} {W : Type w} (M : KripkeModel K W) (w : W)
    (φ : Formula K) : M.Satisfies w φ ↔ (kripkeToClosure M).Satisfies w φ := by
  induction φ generalizing w with
  | var p => rw [KripkeModel.satisfies_var, ClosureModel.satisfies_var, kripkeToClosure_val]
  | top =>
      simp only [ClosureModel.satisfies_top, iff_true]
      exact KripkeModel.satisfies_top M w
  | neg ψ ih => rw [KripkeModel.satisfies_neg, ClosureModel.satisfies_neg, ih]
  | imp ψ χ ih₁ ih₂ => rw [KripkeModel.satisfies_imp, ClosureModel.satisfies_imp, ih₁, ih₂]
  | box ψ ih =>
      rw [KripkeModel.satisfies_box, ClosureModel.satisfies_box, kripkeToClosure_cl,
        idClosure_apply, mem_kripkeToClosure_gen_iff]

theorem kripkeToClosure_truthSet_eq {K : Type u} {W : Type w} (M : KripkeModel K W)
    (φ : Formula K) : (kripkeToClosure M).truthSet φ = M.truthSet φ := by
  ext w
  rw [ClosureModel.mem_truthSet_iff, KripkeModel.mem_truthSet_iff, kripkeToClosure_satisfies_iff]

/-- Every translated closure model $f_K(\mathcal{M}_K)$ satisfies $\mathsf{(KRep)}$. -/
theorem kripkeToClosure_satisfiesKRep {K : Type u} {W : Type w} (M : KripkeModel K W) :
    (kripkeToClosure M).SatisfiesKRep := by
  rw [ClosureModel.satisfiesKRep_iff]
  intro w φ
  refine ⟨fun hφ v hv ↦ by simp only [Set.mem_iInter] at hv; exact hv φ hφ, fun hsub ↦ ?_⟩
  rw [kripkeToClosure_cl, idClosure_apply, kripkeToClosure_gen, KripkeModel.mem_succFormulas_iff]
  intro v hv
  rw [← kripkeToClosure_truthSet_eq]
  refine hsub ?_
  simp only [Set.mem_iInter, kripkeToClosure_cl, idClosure_apply, kripkeToClosure_gen,
    KripkeModel.mem_succFormulas_iff, kripkeToClosure_truthSet_eq]
  exact fun _ hψ ↦ hψ hv

/-- Translation $g_K : \mathbf{CM}_{\mathsf{KRep}} \to \mathbf{KM}$ mapping a closure model
$\mathcal{M} = (W, G, \mathrm{cl}, V)$ to $(W, R^{g_K}, V)$ where
$w R^{g_K} v \iff \forall \varphi \in \mathrm{cl}(G(w)),\; \mathcal{M}, v \models \varphi$. -/
def closureToKripke {K : Type u} {W : Type w} (M : ClosureModel K W) : KripkeModel K W where
  nonempty := M.nonempty
  rel := {p : W × W | ∀ φ ∈ M.cl (M.gen p.1), M.Satisfies p.2 φ}
  val := M.val

lemma closureToKripke_def {K : Type u} {W : Type w} (M : ClosureModel K W) :
    closureToKripke M =
      { nonempty := M.nonempty
        rel := {p : W × W | ∀ φ ∈ M.cl (M.gen p.1), M.Satisfies p.2 φ}
        val := M.val } := by rfl

@[simp, grind =]
theorem mem_closureToKripke_rel_iff {K : Type u} {W : Type w} {M : ClosureModel K W}
    {w v : W} :
    (w, v) ∈ (closureToKripke M).rel ↔ ∀ φ ∈ M.cl (M.gen w), M.Satisfies v φ := by rfl

@[simp]
theorem closureToKripke_val {K : Type u} {W : Type w} (M : ClosureModel K W) :
    (closureToKripke M).val = M.val := by rfl

/-- Successor characterization $R^{g_K}[w] = \bigcap_{\varphi \in \mathrm{cl}(G(w))}
\llbracket \varphi \rrbracket_{\mathcal{M}}$ for `closureToKripke M`. -/
theorem closureToKripke_rel_succ {K : Type u} {W : Type w} (M : ClosureModel K W) (w : W) :
    (closureToKripke M).rel.succ w = ⋂ φ ∈ M.cl (M.gen w), M.truthSet φ := by
  ext v; simp [SetRel.mem_succ_iff]

/-- On any closure model satisfying $\mathsf{(KRep)}$, $g_K$ preserves satisfaction of every modal
formula at every world. -/
theorem closureToKripke_satisfies_iff {K : Type u} {W : Type w} {M : ClosureModel K W}
    (hM : M.SatisfiesKRep) (w : W) (φ : Formula K) :
    M.Satisfies w φ ↔ (closureToKripke M).Satisfies w φ := by
  induction φ generalizing w with
  | var p => rw [ClosureModel.satisfies_var, KripkeModel.satisfies_var, closureToKripke_val]
  | top =>
      simp only [ClosureModel.satisfies_top, true_iff]
      exact KripkeModel.satisfies_top (closureToKripke M) w
  | neg ψ ih => rw [ClosureModel.satisfies_neg, KripkeModel.satisfies_neg, ih]
  | imp ψ χ ih₁ ih₂ => rw [ClosureModel.satisfies_imp, KripkeModel.satisfies_imp, ih₁, ih₂]
  | box ψ ih =>
      rw [ClosureModel.satisfies_box, KripkeModel.satisfies_box]
      refine ⟨fun hψ v hrel ↦ (ih v).mp ((mem_closureToKripke_rel_iff.mp hrel) ψ hψ),
        fun hall ↦ ?_⟩
      by_contra hnot
      rcases (M.satisfiesKRep_iff_exists_sep.mp hM) w ψ hnot with ⟨v, hvcl, hnv⟩
      exact hnv ((ih v).mpr (hall v (mem_closureToKripke_rel_iff.mpr hvcl)))

/-- Mutual truth-preserving representation theorem between Kripke models $\mathbf{KM}$ and
Kripke-representable closure models $\mathbf{CM}_{\mathsf{KRep}}$. -/
theorem kripke_closure_representation (K : Type u) (W : Type w) :
    (∀ M : KripkeModel K W,
      (kripkeToClosure M).SatisfiesKRep ∧
        ∀ (w : W) (φ : Formula K), M.Satisfies w φ ↔ (kripkeToClosure M).Satisfies w φ) ∧
    (∀ M : ClosureModel K W, M.SatisfiesKRep →
      ∀ (w : W) (φ : Formula K), M.Satisfies w φ ↔ (closureToKripke M).Satisfies w φ) :=
  ⟨fun M ↦ ⟨kripkeToClosure_satisfiesKRep M, kripkeToClosure_satisfies_iff M⟩,
    fun _ hM ↦ closureToKripke_satisfies_iff hM⟩

/-! ### Canonical Kripke Representability of $\mathcal{M}_{\{\mathsf{G, K}\}}$ and Logical
Equivalences -/

private lemma derives_box_conjList_of_GK {K : Type u} {Θ : Set (Formula K)} :
    ∀ (l : List (Formula K)),
      (∀ γ ∈ l, Derives {.G, .K} Θ γ.box) → Derives {.G, .K} Θ (Formula.conjList l).box
  | [], _ => by
      rw [Formula.conjList_nil]
      exact derives_of_mem_logic
        (mem_logic_iff.mpr (.gen (by simp) (.taut Formula.isTautology_top)))
  | γ :: tl, hl => by
      rw [Formula.conjList_cons]
      have hdγ := hl γ List.mem_cons_self
      have hdtl := derives_box_conjList_of_GK tl fun χ hχ ↦ hl χ (List.mem_cons_of_mem γ hχ)
      have ht :
          (γ.imp ((Formula.conjList tl).imp (γ.and (Formula.conjList tl)))).IsTautology := by
        rw [Formula.isTautology_iff]; intro v b
        simp only [Formula.propEval_imp, Formula.propEval_and]
        cases γ.propEval v b <;> cases (Formula.conjList tl).propEval v b <;> rfl
      have hbox_imp :
          (γ.imp ((Formula.conjList tl).imp (γ.and (Formula.conjList tl)))).box ∈
            logic {.G, .K} := mem_logic_iff.mpr (.gen (by simp) (.taut ht))
      have haxK₁ :
          γ.axK ((Formula.conjList tl).imp (γ.and (Formula.conjList tl))) ∈ logic {.G, .K} :=
        mem_logic_iff.mpr (.ax (by simp) (by simp [axiomPrinciples_def])
          (mem_axiomSchema_K.mpr ⟨_, _, rfl⟩))
      have haxK₂ :
          (Formula.conjList tl).axK (γ.and (Formula.conjList tl)) ∈ logic {.G, .K} :=
        mem_logic_iff.mpr (.ax (by simp) (by simp [axiomPrinciples_def])
          (mem_axiomSchema_K.mpr ⟨_, _, rfl⟩))
      have hstep₁ :=
        ((derives_of_mem_logic (Formula.axK_def _ _ ▸ haxK₁)).mp
          (derives_of_mem_logic hbox_imp)).mp hdγ
      exact ((derives_of_mem_logic (Formula.axK_def _ _ ▸ haxK₂)).mp hstep₁).mp hdtl

/-- The full canonical closure model $\mathcal{M}_{\{\mathsf{G, K}\}}$ for the minimal normal
modal logic $\mathbf{K}$ satisfies $\mathsf{(KRep)}$. -/
theorem canonicalModel_GK_satisfiesKRep (K : Type u) :
    (canonicalModel K {.G, .K}).SatisfiesKRep := by
  rw [ClosureModel.satisfiesKRep_iff_exists_sep]; intro Γ φ hnot
  rw [canonicalModel_cl, canonicalModel_gen, mem_fullCl_canonicalGen_iff] at hnot
  have hnot_der : ¬ Derives {.G, .K} (canonicalGen Γ) φ := by
    intro hd; rcases derives_iff.mp hd with ⟨l, hl, himp⟩
    have hd_conj := derives_box_conjList_of_GK l fun γ hγ ↦
      derives_of_mem (mem_canonicalGen_iff.mp (hl γ hγ))
    have hbox_imp : ((Formula.conjList l).imp φ).box ∈ logic {.G, .K} :=
      mem_logic_iff.mpr (.gen (by simp) (mem_logic_iff.mp himp))
    have haxK : (Formula.conjList l).axK φ ∈ logic {.G, .K} :=
      mem_logic_iff.mpr (.ax (by simp) (by simp [axiomPrinciples_def])
        (mem_axiomSchema_K.mpr ⟨_, _, rfl⟩))
    exact hnot (Γ.2.mem_of_derives (((derives_of_mem_logic (Formula.axK_def _ _ ▸ haxK)).mp
      (derives_of_mem_logic hbox_imp)).mp hd_conj))
  obtain ⟨Δ, hsub, hΔ⟩ :=
    exists_maxConsistent_superset ((not_derives_iff_isConsistent_insert_neg _ φ).mp hnot_der)
  refine ⟨⟨Δ, hΔ⟩, fun ψ hψ ↦ ?_, ?_⟩
  · rw [canonicalModel_cl, canonicalModel_gen, mem_fullCl_canonicalGen_iff] at hψ
    exact (truth_lemma_full ⟨Δ, hΔ⟩ ψ).mpr
      (hsub (Set.mem_insert_of_mem φ.neg (mem_canonicalGen_iff.mpr hψ)))
  · rw [truth_lemma_full]
    exact (hΔ.neg_mem_iff φ).mp (hsub (Set.mem_insert φ.neg (canonicalGen Γ)))

/-- Universe-polymorphic coincidence $\mathsf{Log}(\mathbf{KM}) =
\mathsf{Log}(\mathbf{CM}_{\mathsf{KRep}})$. -/
theorem logicOfKripkeModelsUniv_eq_logicOfKRepModelsUniv (K : Type u) :
    logicOfKripkeModelsUniv.{u, w} (K := K) = logicOfKRepModelsUniv.{u, w} (K := K) := by
  ext φ; simp only [mem_logicOfKripkeModelsUniv_iff, mem_logicOfKRepModelsUniv_iff,
    KripkeModel.valid_iff, ClosureModel.valid_iff]
  exact ⟨fun h W M hM w ↦ (closureToKripke_satisfies_iff hM w φ).mpr (h W (closureToKripke M) w),
    fun h W M w ↦ (kripkeToClosure_satisfies_iff M w φ).mpr
      (h W (kripkeToClosure M) (kripkeToClosure_satisfiesKRep M) w)⟩

/-- Equivalence of the logics determined by Kripke models, Kripke-representable closure models,
closure models satisfying $(\mathsf{G}_{\mathcal{M}})$ and $\mathsf{(K)}$, and $\mathbf{K} =
L_{\{\mathsf{G, K}\}}$. -/
theorem kripke_closure_equivalence (K : Type u) :
    logicOfKripkeModels (K := K) = logicOfKRepModels (K := K) ∧
      logicOfKRepModels (K := K) = logicOfClosureModels (K := K) {.GM, .K} ∧
      logicOfClosureModels (K := K) {.GM, .K} = logicK K := by
  have hGMK : logicOfClosureModels (K := K) {.GM, .K} = logicK K := by
    refine (logicOfClosureModels_eq_logic (K := K) (Λ := {.G, .K}) (Λ' := {.GM, .K})
      (by rintro Y (rfl | rfl) <;> simp) (by simp) (by simp) ?_).2
    intro X hX; rw [axiomPrinciples_def] at hX
    rcases hX with rfl | rfl | rfl | rfl <;>
      simp [ModalPrinciple.toModelCondition_M, ModalPrinciple.toModelCondition_C,
        ModalPrinciple.toModelCondition_N, ModalPrinciple.toModelCondition_K]
  have hKRep_eq : logicOfKRepModels (K := K) = logicOfClosureModels (K := K) {.GM, .K} := by
    apply Set.Subset.antisymm
    · intro φ hφ
      have hval := (mem_logicOfKRepModelsUniv_iff.mp hφ) (MCS K {.G, .K})
        (canonicalModel K {.G, .K}) (canonicalModel_GK_satisfiesKRep K)
      rw [hGMK]; change φ ∈ logic {.G, .K}
      rw [← canonicalModel_logic_eq_logic K {.G, .K}, ClosureModel.mem_logic_iff]
      exact hval
    · intro φ hφ; rw [mem_logicOfKRepModelsUniv_iff]; intro W M hM
      refine (mem_logicOfClosureModelsUniv_iff.mp hφ) W M
        (ClosureModel.satisfiesAllCond_iff.mpr ?_)
      rintro Y (rfl | rfl)
      · exact (ClosureModel.satisfiesCond_GM M).mpr hM.satisfiesModelG
      · exact (ClosureModel.satisfiesCond_K M).mpr hM.satisfiesK
  exact ⟨logicOfKripkeModelsUniv_eq_logicOfKRepModelsUniv.{u, u} K, hKRep_eq, hGMK⟩

/-- Every closure model satisfies $(\mathsf{G}_{\mathcal{M}})$ and $\mathsf{(K)}$ if and only if
it satisfies $(\mathsf{E}_{\mathcal{M}})$, $\mathsf{(M)}$, $\mathsf{(C)}$, and $\mathsf{(N)}$. -/
theorem ClosureModel.satisfiesAllCond_GM_K_iff_EM_M_C_N {K : Type u} {W : Type w}
    (M : ClosureModel K W) :
    M.SatisfiesAllCond {.GM, .K} ↔ M.SatisfiesAllCond {.EM, .M, .C, .N} := by
  simp only [ClosureModel.satisfiesAllCond_iff]
  constructor
  · intro h
    have hG := ClosureModel.satisfiesModelG_iff.mp ((M.satisfiesCond_GM).mp (h .GM (by simp)))
    have hK := ClosureFrame.satisfiesK_iff.mp ((M.satisfiesCond_K).mp (h .K (by simp)))
    rintro Y (rfl | rfl | rfl | rfl)
    · rw [M.satisfiesCond_EM, ClosureModel.satisfiesModelE_iff]; intro w φ ψ hiff
      have h1 : M.Valid (φ.imp ψ) := ClosureModel.valid_iff.mpr fun u ↦ by
        have hu := ClosureModel.valid_iff.mp hiff u
        simp only [ClosureModel.satisfies_iff, ClosureModel.satisfies_imp] at hu ⊢; exact hu.mp
      have h2 : M.Valid (ψ.imp φ) := ClosureModel.valid_iff.mpr fun u ↦ by
        have hu := ClosureModel.valid_iff.mp hiff u
        simp only [ClosureModel.satisfies_iff, ClosureModel.satisfies_imp] at hu ⊢; exact hu.mpr
      exact ⟨fun hφ ↦ hK w φ ψ hφ (hG w _ h1), fun hψ ↦ hK w ψ φ hψ (hG w _ h2)⟩
    · rw [M.satisfiesCond_M, ClosureFrame.satisfiesM_iff]; intro w φ ψ hand
      have h1 : M.Valid ((φ.and ψ).imp φ) := ClosureModel.valid_iff.mpr fun u ↦ by
        simp only [ClosureModel.satisfies_imp, ClosureModel.satisfies_and]; tauto
      have h2 : M.Valid ((φ.and ψ).imp ψ) := ClosureModel.valid_iff.mpr fun u ↦ by simp
      exact ⟨hK w _ _ hand (hG w _ h1), hK w _ _ hand (hG w _ h2)⟩
    · rw [M.satisfiesCond_C, ClosureFrame.satisfiesC_iff]; intro w φ ψ hφ hψ
      have h1 : M.Valid (φ.imp (ψ.imp (φ.and ψ))) := ClosureModel.valid_iff.mpr fun u ↦ by
        simp only [ClosureModel.satisfies_imp, ClosureModel.satisfies_and]; tauto
      exact hK w ψ _ hψ (hK w φ _ hφ (hG w _ h1))
    · rw [M.satisfiesCond_N, ClosureFrame.satisfiesN_iff]
      exact fun w ↦ hG w .top (ClosureModel.valid_iff.mpr fun u ↦ M.satisfies_top u)
  · intro h
    have hE := ClosureModel.satisfiesModelE_iff.mp ((M.satisfiesCond_EM).mp (h .EM (by simp)))
    have hM := ClosureFrame.satisfiesM_iff.mp ((M.satisfiesCond_M).mp (h .M (by simp)))
    have hC := ClosureFrame.satisfiesC_iff.mp ((M.satisfiesCond_C).mp (h .C (by simp)))
    have hN := ClosureFrame.satisfiesN_iff.mp ((M.satisfiesCond_N).mp (h .N (by simp)))
    rintro Y (rfl | rfl)
    · rw [M.satisfiesCond_GM, ClosureModel.satisfiesModelG_iff]; intro w φ hval
      have hiff : M.Valid (φ.iff .top) :=
        ClosureModel.valid_iff.mpr fun u ↦ by simp [ClosureModel.valid_iff.mp hval u]
      exact (hE w φ .top hiff).mpr (hN w)
    · rw [M.satisfiesCond_K, ClosureFrame.satisfiesK_iff]; intro w φ ψ hφ himp
      have hiff : M.Valid ((φ.and (φ.imp ψ)).iff (φ.and ψ)) :=
        ClosureModel.valid_iff.mpr fun u ↦ by
          simp only [ClosureModel.satisfies_iff, ClosureModel.satisfies_and,
            ClosureModel.satisfies_imp]; tauto
      exact (hM w φ ψ ((hE w _ _ hiff).mp (hC w φ (φ.imp ψ) hφ himp))).2

/-- Equivalence $\mathsf{Log}(\mathbf{CM}_{\mathsf{KRep}}) =
\mathsf{Log}(\mathbf{CM}_{\mathsf{EMCN}})$. -/
theorem logicOfKRepModels_eq_logicOfClosureModels_EMCN (K : Type u) :
    logicOfKRepModels (K := K) = logicOfClosureModels (K := K) {.EM, .M, .C, .N} := by
  have ⟨_, hKRep, _⟩ := kripke_closure_equivalence K
  refine hKRep.trans ?_
  ext φ; simp only [mem_logicOfClosureModelsUniv_iff]
  exact forall₂_congr fun _ M ↦ imp_congr_left M.satisfiesAllCond_GM_K_iff_EM_M_C_N

/-- Equivalent classical-regular axiomatization of the minimal normal modal logic $\mathbf{K}$:
$L_{\{\mathsf{G, K}\}} = L_{\{\mathsf{E, M, C, N}\}}$. -/
theorem logicK_eq_logic_EMCN (K : Type u) :
    logicK K = logic {.E, .M, .C, .N} := by
  have ⟨_, hKRep, hGMK⟩ := kripke_closure_equivalence K
  have hEMCN : logicOfClosureModels (K := K) {.EM, .M, .C, .N} = logic {.E, .M, .C, .N} := by
    refine (logicOfClosureModels_eq_logic (K := K)
      (Λ := {.E, .M, .C, .N}) (Λ' := {.EM, .M, .C, .N})
      (by rintro Y (rfl | rfl | rfl | rfl) <;> simp) (by simp) (by simp) ?_).2
    intro X hX; rw [axiomPrinciples_def] at hX
    rcases hX with rfl | rfl | rfl | rfl <;>
      simp [ModalPrinciple.toModelCondition_M, ModalPrinciple.toModelCondition_C,
        ModalPrinciple.toModelCondition_N, ModalPrinciple.toModelCondition_K]
  exact hGMK.symm.trans
    ((hKRep.symm.trans (logicOfKRepModels_eq_logicOfClosureModels_EMCN K)).trans hEMCN)

end Papers.arxiv_2610_01433
