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

public import Papers.arxiv_2610_01433.Logics

/-!
# Full Canonical Closure Models, Strong Completeness, and Model-Condition Equivalence

This module formalizes Subsection 3.2 (`main.tex:504-576`) and the opening model-condition
equivalence of Section 4 (`main.tex:597-609`) of Yuki Nishimura, *Closure Semantics for Weak Modal
Logics: Completeness and Representations* (`arXiv:2610.01433v2`), under standard Lean axioms.

When the principle set $\Lambda \subseteq \{\mathsf{E, G, M, C, N, K}\}$ may contain the modal
inference rules $\mathsf{E}$ or $\mathsf{G}$, completeness is proved via the full canonical closure
model $\mathcal{M}_\Lambda$ whose worlds are all maximally $L_\Lambda$-consistent sets (`MCS K Λ`)
and whose closure operator $\mathrm{cl}_\Lambda$ (`fullCl`) closes generators under $L_\Lambda$
(when $\mathsf{G} \in \Lambda$), $\{\top\}$ (when $\mathsf{N} \in \Lambda$), and the syntactic
clauses for $\mathsf{M}$, $\mathsf{C}$, and $\mathsf{K}$.

## Main declarations

- `fullStage`, `fullCl`: stagewise construction and $\omega$-union of the full canonical closure
  operator $\mathrm{cl}_\Lambda$.
- `canonicalGen`, `canonicalFrame`, `canonicalModel`: canonical generator, canonical closure frame
  $\mathcal{F}_\Lambda$, and canonical closure model $\mathcal{M}_\Lambda$ over `MCS K Λ`.
- `fullStage_derives_box`, `reflection_full`, `mem_fullCl_canonicalGen_iff`: reflection lemma
  relating membership in $\mathrm{cl}_\Lambda(G(\Gamma))$ to $\Box \varphi \in \Gamma$.
- `truth_lemma_full`, `canonicalModel_logic_eq_logic`: canonical truth lemma and identification
  $\mathsf{Log}(\mathcal{M}_\Lambda) = L_\Lambda$.
- `canonicalModel_satisfiesModelE`, `canonicalModel_satisfiesModelG`, `corresponding_lemma_full`:
  model-level and frame-level satisfaction of all principles in $\Lambda$ by $\mathcal{M}_\Lambda$.
- `completeness_full`, `derives_iff_entailsMod`: strong completeness of $L_\Lambda$ with respect to
  $\mathbf{CF}_\Lambda$.
- `logicOfClosureModels_toModelCondition_eq_logic`, `logicOfClosureModels_eq_logic`: coincidence of
  $\mathsf{Log}(\mathbf{CM}_\Lambda)$, $\mathsf{Log}(\mathbf{CM}_{\Lambda'})$, and $L_\Lambda$
  under replacement of $(\mathsf{E}), (\mathsf{G})$ by $(\mathsf{E}_{\mathcal{M}}),
  (\mathsf{G}_{\mathcal{M}})$.

## Source correspondence

- Subsection 3.2:
  - Definition 3.15 (`\label{def:closure-full}`, `main.tex:511-523`): `fullStage`, `fullCl`.
  - Definition 3.16 (`\label{def:countermodel-full}`, `main.tex:525-535`): `canonicalGen`,
    `canonicalFrame`, `canonicalModel`.
  - Lemma 3.17 (`\label{lem:reflection-full}`, `main.tex:537-546`): `fullStage_derives_box`,
    `reflection_full`, `mem_fullCl_canonicalGen_iff`.
  - Lemma 3.18 (`\label{lem:truth-lemma-full}`, `main.tex:548-555`): `truth_lemma_full`,
    `canonicalModel_logic_eq_logic`.
  - Lemma 3.19 (`\label{lem:corresponding-lemma-full}`, `main.tex:557-569`):
    `canonicalModel_satisfiesModelE`, `canonicalModel_satisfiesModelG`, `corresponding_lemma_full`.
  - Theorem 3.20 (`main.tex:571-576`): `completeness_full`, `derives_iff_entailsMod`.
- Section 4, Proposition 4.1 (`main.tex:597-609`):
  `logicOfClosureModels_toModelCondition_eq_logic`, `logicOfClosureModels_eq_logic`,
  `logicOfClosureModels_toModelCondition_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_01433

universe u

/-! ### Full Canonical Closure Operator $\mathrm{cl}_\Lambda$ -/

/-- Stage $n$ of the inductive construction $(\Gamma^\Lambda_n)_{n \in \omega}$ for the full
canonical closure operator $\mathrm{cl}_\Lambda(\Gamma)$ over $\Lambda \subseteq
\{\mathsf{E, G, M, C, N, K}\}$. -/
def fullStage {K : Type u} (Λ : Set ModalPrinciple) (Γ : Set (Formula K)) :
    ℕ → Set (Formula K)
  | 0 => Γ ∪ {φ | .G ∈ Λ ∧ φ ∈ logic Λ} ∪ {φ | .N ∈ Λ ∧ φ = .top}
  | n + 1 =>
      fullStage Λ Γ n ∪
        {ψ | .M ∈ Λ ∧ ∃ χ, ψ.and χ ∈ fullStage Λ Γ n ∨ χ.and ψ ∈ fullStage Λ Γ n} ∪
        {θ | .C ∈ Λ ∧ ∃ ψ χ, ψ ∈ fullStage Λ Γ n ∧ χ ∈ fullStage Λ Γ n ∧ θ = ψ.and χ} ∪
        {χ | .K ∈ Λ ∧ ∃ ψ, ψ ∈ fullStage Λ Γ n ∧ ψ.imp χ ∈ fullStage Λ Γ n}

@[simp, grind =]
theorem fullStage_zero {K : Type u} (Λ : Set ModalPrinciple) (Γ : Set (Formula K)) :
    fullStage Λ Γ 0 = Γ ∪ {φ | .G ∈ Λ ∧ φ ∈ logic Λ} ∪ {φ | .N ∈ Λ ∧ φ = .top} := by
  rfl

@[simp, grind =]
theorem fullStage_succ {K : Type u} (Λ : Set ModalPrinciple) (Γ : Set (Formula K)) (n : ℕ) :
    fullStage Λ Γ (n + 1) =
      fullStage Λ Γ n ∪
        {ψ | .M ∈ Λ ∧ ∃ χ, ψ.and χ ∈ fullStage Λ Γ n ∨ χ.and ψ ∈ fullStage Λ Γ n} ∪
        {θ | .C ∈ Λ ∧ ∃ ψ χ, ψ ∈ fullStage Λ Γ n ∧ χ ∈ fullStage Λ Γ n ∧ θ = ψ.and χ} ∪
        {χ | .K ∈ Λ ∧ ∃ ψ, ψ ∈ fullStage Λ Γ n ∧ ψ.imp χ ∈ fullStage Λ Γ n} := by
  rfl

theorem subset_fullStage_zero {K : Type u} {Λ : Set ModalPrinciple} {Γ : Set (Formula K)} :
    Γ ⊆ fullStage Λ Γ 0 := by
  intro φ hφ
  rw [fullStage_zero]
  exact Or.inl (Or.inl hφ)

theorem fullStage_subset_succ {K : Type u} {Λ : Set ModalPrinciple} {Γ : Set (Formula K)}
    (n : ℕ) : fullStage Λ Γ n ⊆ fullStage Λ Γ (n + 1) := by
  intro φ hφ
  rw [fullStage_succ]
  exact Or.inl (Or.inl (Or.inl hφ))

theorem fullStage_mono {K : Type u} {Λ : Set ModalPrinciple} {Γ : Set (Formula K)}
    {m n : ℕ} (h : m ≤ n) : fullStage Λ Γ m ⊆ fullStage Λ Γ n := by
  induction h with
  | refl => exact Set.Subset.rfl
  | @step k _ ih => exact ih.trans (fullStage_subset_succ k)

/-- Full canonical closure operator $\mathrm{cl}_\Lambda(\Gamma) = \bigcup_{n \in \omega}
\Gamma^\Lambda_n$. -/
def fullCl {K : Type u} (Λ : Set ModalPrinciple) (Γ : Set (Formula K)) : Set (Formula K) :=
  ⋃ n : ℕ, fullStage Λ Γ n

lemma fullCl_def {K : Type u} (Λ : Set ModalPrinciple) (Γ : Set (Formula K)) :
    fullCl Λ Γ = ⋃ n : ℕ, fullStage Λ Γ n := by
  rfl

@[simp, grind =]
theorem mem_fullCl_iff {K : Type u} {Λ : Set ModalPrinciple} {Γ : Set (Formula K)}
    {φ : Formula K} : φ ∈ fullCl Λ Γ ↔ ∃ n : ℕ, φ ∈ fullStage Λ Γ n := by
  rw [fullCl_def, Set.mem_iUnion]

theorem subset_fullCl {K : Type u} {Λ : Set ModalPrinciple} {Γ : Set (Formula K)} :
    Γ ⊆ fullCl Λ Γ := by
  intro φ hφ
  exact mem_fullCl_iff.mpr ⟨0, subset_fullStage_zero hφ⟩

theorem logic_subset_fullCl {K : Type u} {Λ : Set ModalPrinciple} {Γ : Set (Formula K)}
    (hG : .G ∈ Λ) : logic Λ ⊆ fullCl Λ Γ := by
  intro φ hφ
  refine mem_fullCl_iff.mpr ⟨0, ?_⟩
  rw [fullStage_zero]
  exact Or.inl (Or.inr ⟨hG, hφ⟩)

theorem top_mem_fullCl {K : Type u} {Λ : Set ModalPrinciple} {Γ : Set (Formula K)}
    (hN : .N ∈ Λ) : .top ∈ fullCl Λ Γ := by
  refine mem_fullCl_iff.mpr ⟨0, ?_⟩
  rw [fullStage_zero]
  exact Or.inr ⟨hN, rfl⟩

theorem and_left_mem_fullCl {K : Type u} {Λ : Set ModalPrinciple} {Γ : Set (Formula K)}
    (hM : .M ∈ Λ) {φ ψ : Formula K} (h : φ.and ψ ∈ fullCl Λ Γ) : φ ∈ fullCl Λ Γ := by
  rcases mem_fullCl_iff.mp h with ⟨n, hn⟩
  refine mem_fullCl_iff.mpr ⟨n + 1, ?_⟩
  rw [fullStage_succ]
  exact Or.inl (Or.inl (Or.inr ⟨hM, ψ, Or.inl hn⟩))

theorem and_right_mem_fullCl {K : Type u} {Λ : Set ModalPrinciple} {Γ : Set (Formula K)}
    (hM : .M ∈ Λ) {φ ψ : Formula K} (h : φ.and ψ ∈ fullCl Λ Γ) : ψ ∈ fullCl Λ Γ := by
  rcases mem_fullCl_iff.mp h with ⟨n, hn⟩
  refine mem_fullCl_iff.mpr ⟨n + 1, ?_⟩
  rw [fullStage_succ]
  exact Or.inl (Or.inl (Or.inr ⟨hM, φ, Or.inr hn⟩))

theorem and_mem_fullCl {K : Type u} {Λ : Set ModalPrinciple} {Γ : Set (Formula K)}
    (hC : .C ∈ Λ) {φ ψ : Formula K} (hφ : φ ∈ fullCl Λ Γ) (hψ : ψ ∈ fullCl Λ Γ) :
    φ.and ψ ∈ fullCl Λ Γ := by
  rcases mem_fullCl_iff.mp hφ with ⟨n₁, hn₁⟩
  rcases mem_fullCl_iff.mp hψ with ⟨n₂, hn₂⟩
  refine mem_fullCl_iff.mpr ⟨max n₁ n₂ + 1, ?_⟩
  rw [fullStage_succ]
  exact Or.inl (Or.inr ⟨hC, φ, ψ,
    fullStage_mono (Nat.le_max_left n₁ n₂) hn₁,
    fullStage_mono (Nat.le_max_right n₁ n₂) hn₂, rfl⟩)

theorem imp_mp_mem_fullCl {K : Type u} {Λ : Set ModalPrinciple} {Γ : Set (Formula K)}
    (hK : .K ∈ Λ) {φ ψ : Formula K} (hφ : φ ∈ fullCl Λ Γ) (himp : φ.imp ψ ∈ fullCl Λ Γ) :
    ψ ∈ fullCl Λ Γ := by
  rcases mem_fullCl_iff.mp hφ with ⟨n₁, hn₁⟩
  rcases mem_fullCl_iff.mp himp with ⟨n₂, hn₂⟩
  refine mem_fullCl_iff.mpr ⟨max n₁ n₂ + 1, ?_⟩
  rw [fullStage_succ]
  exact Or.inr ⟨hK, φ,
    fullStage_mono (Nat.le_max_left n₁ n₂) hn₁,
    fullStage_mono (Nat.le_max_right n₁ n₂) hn₂⟩

/-! ### Full Canonical Frame and Canonical Model $\mathcal{M}_\Lambda$ -/

/-- Canonical generator $G(\Gamma) = \{\varphi \in \mathbf{MF} \mid \Box \varphi \in \Gamma\}$ at a
maximally $L_\Lambda$-consistent set $\Gamma$. -/
def canonicalGen {K : Type u} {Λ : Set ModalPrinciple} (Γ : MCS K Λ) : Set (Formula K) :=
  {φ : Formula K | φ.box ∈ Γ.1}

lemma canonicalGen_def {K : Type u} {Λ : Set ModalPrinciple} (Γ : MCS K Λ) :
    canonicalGen Γ = {φ : Formula K | φ.box ∈ Γ.1} := by
  rfl

@[simp, grind =]
theorem mem_canonicalGen_iff {K : Type u} {Λ : Set ModalPrinciple} {Γ : MCS K Λ}
    {φ : Formula K} : φ ∈ canonicalGen Γ ↔ φ.box ∈ Γ.1 := by
  rfl

/-- Full canonical closure frame $\mathcal{F}_\Lambda = (\mathrm{MCS}(K, \Lambda), G,
\mathrm{cl}_\Lambda)$. -/
def canonicalFrame (K : Type u) (Λ : Set ModalPrinciple) : ClosureFrame K (MCS K Λ) where
  gen := canonicalGen
  cl := fullCl Λ

lemma canonicalFrame_def (K : Type u) (Λ : Set ModalPrinciple) :
    canonicalFrame K Λ = { gen := canonicalGen, cl := fullCl Λ } := by
  rfl

@[simp]
theorem canonicalFrame_gen (K : Type u) (Λ : Set ModalPrinciple) :
    (canonicalFrame K Λ).gen = canonicalGen := by
  rfl

@[simp]
theorem canonicalFrame_cl (K : Type u) (Λ : Set ModalPrinciple) :
    (canonicalFrame K Λ).cl = fullCl Λ := by
  rfl

/-- Full canonical closure model $\mathcal{M}_\Lambda = (\mathcal{F}_\Lambda, V)$ with canonical
valuation $V(p) = \{\Gamma \in \mathrm{MCS}(K, \Lambda) \mid p \in \Gamma\}$. -/
def canonicalModel (K : Type u) (Λ : Set ModalPrinciple) : ClosureModel K (MCS K Λ) where
  toClosureFrame := canonicalFrame K Λ
  val p := {Γ : MCS K Λ | .var p ∈ Γ.1}

lemma canonicalModel_def (K : Type u) (Λ : Set ModalPrinciple) :
    canonicalModel K Λ =
      { toClosureFrame := canonicalFrame K Λ
        val := fun p ↦ {Γ : MCS K Λ | .var p ∈ Γ.1} } := by
  rfl

@[simp]
theorem canonicalModel_toClosureFrame (K : Type u) (Λ : Set ModalPrinciple) :
    (canonicalModel K Λ).toClosureFrame = canonicalFrame K Λ := by
  rfl

theorem canonicalModel_gen (K : Type u) (Λ : Set ModalPrinciple) :
    (canonicalModel K Λ).gen = canonicalGen := by
  rfl

theorem canonicalModel_cl (K : Type u) (Λ : Set ModalPrinciple) :
    (canonicalModel K Λ).cl = fullCl Λ := by
  rfl

lemma canonicalModel_val (K : Type u) (Λ : Set ModalPrinciple) (p : K) :
    (canonicalModel K Λ).val p = {Γ : MCS K Λ | .var p ∈ Γ.1} := by
  rfl

@[simp, grind =]
theorem mem_canonicalModel_val_iff {K : Type u} {Λ : Set ModalPrinciple} {p : K}
    {Γ : MCS K Λ} : Γ ∈ (canonicalModel K Λ).val p ↔ .var p ∈ Γ.1 := by
  rfl

/-! ### Reflection Lemma, Truth Lemma, Correspondence, and Strong Completeness -/

private lemma taut_and_left {K : Type u} (φ ψ : Formula K) :
    ((φ.and ψ).imp φ).IsTautology := by
  rw [Formula.isTautology_iff]
  intro v b
  simp only [Formula.propEval_imp, Formula.propEval_and]
  cases φ.propEval v b <;> cases ψ.propEval v b <;> rfl

private lemma taut_and_right {K : Type u} (φ ψ : Formula K) :
    ((φ.and ψ).imp ψ).IsTautology := by
  rw [Formula.isTautology_iff]
  intro v b
  simp only [Formula.propEval_imp, Formula.propEval_and]
  cases φ.propEval v b <;> cases ψ.propEval v b <;> rfl

private lemma taut_imp_and {K : Type u} (φ ψ : Formula K) :
    (φ.imp (ψ.imp (φ.and ψ))).IsTautology := by
  rw [Formula.isTautology_iff]
  intro v b
  simp only [Formula.propEval_imp, Formula.propEval_and]
  cases φ.propEval v b <;> cases ψ.propEval v b <;> rfl

/-- Every formula in stage $n$ of $\mathrm{cl}_\Lambda(G(\Gamma))$ has its necessitation
$\Box \varphi$ derivable from $\Gamma$ in $L_\Lambda$. -/
theorem fullStage_derives_box {K : Type u} {Λ : Set ModalPrinciple} (Γ : MCS K Λ) :
    ∀ (n : ℕ) {φ : Formula K}, φ ∈ fullStage Λ (canonicalGen Γ) n → Derives Λ Γ.1 φ.box
  | 0, φ, h => by
      rw [fullStage_zero] at h
      rcases h with (hgen | ⟨hG, hlogic⟩) | ⟨hN, rfl⟩
      · exact derives_of_mem (mem_canonicalGen_iff.mp hgen)
      · exact derives_of_mem_logic (mem_logic_iff.mpr (.gen hG (mem_logic_iff.mp hlogic)))
      · have haxN : (Formula.top : Formula K).box ∈ logic Λ := by
          rw [← Formula.axN_def, mem_logic_iff]
          exact .ax hN (by simp [axiomPrinciples_def]) (by simp)
        exact derives_of_mem_logic haxN
  | n + 1, φ, h => by
      rw [fullStage_succ] at h
      rcases h with ((hprev | ⟨hM, χ, hMcase⟩) | ⟨hC, ψ, χ, hψ, hχ, rfl⟩) | ⟨hK, ψ, hψ, himp⟩
      · exact fullStage_derives_box Γ n hprev
      · have haxM_mem : ∀ θ₁ θ₂ : Formula K, θ₁.axM θ₂ ∈ logic Λ := fun θ₁ θ₂ ↦
          mem_logic_iff.mpr (.ax hM (by simp [axiomPrinciples_def])
            (mem_axiomSchema_M.mpr ⟨θ₁, θ₂, rfl⟩))
        rcases hMcase with hl | hr
        · have hd := fullStage_derives_box Γ n hl
          have hboth : Derives Λ Γ.1 (φ.box.and χ.box) :=
            (derives_of_mem_logic (Formula.axM_def φ χ ▸ haxM_mem φ χ)).mp hd
          exact (derives_of_mem_logic
            (mem_logic_iff.mpr (.taut (taut_and_left φ.box χ.box)))).mp hboth
        · have hd := fullStage_derives_box Γ n hr
          have hboth : Derives Λ Γ.1 (χ.box.and φ.box) :=
            (derives_of_mem_logic (Formula.axM_def χ φ ▸ haxM_mem χ φ)).mp hd
          exact (derives_of_mem_logic
            (mem_logic_iff.mpr (.taut (taut_and_right χ.box φ.box)))).mp hboth
      · have hdψ := fullStage_derives_box Γ n hψ
        have hdχ := fullStage_derives_box Γ n hχ
        have hpair : Derives Λ Γ.1 (ψ.box.and χ.box) :=
          ((derives_of_mem_logic
            (mem_logic_iff.mpr (.taut (taut_imp_and ψ.box χ.box)))).mp hdψ).mp hdχ
        have haxC : ψ.axC χ ∈ logic Λ :=
          mem_logic_iff.mpr (.ax hC (by simp [axiomPrinciples_def])
            (mem_axiomSchema_C.mpr ⟨ψ, χ, rfl⟩))
        exact (derives_of_mem_logic (Formula.axC_def ψ χ ▸ haxC)).mp hpair
      · have hdψ := fullStage_derives_box Γ n hψ
        have hdimp := fullStage_derives_box Γ n himp
        have haxK : ψ.axK φ ∈ logic Λ :=
          mem_logic_iff.mpr (.ax hK (by simp [axiomPrinciples_def])
            (mem_axiomSchema_K.mpr ⟨ψ, φ, rfl⟩))
        exact ((derives_of_mem_logic (Formula.axK_def ψ φ ▸ haxK)).mp hdimp).mp hdψ

/-- Reflection lemma for the full canonical closure: if
$\varphi \in \mathrm{cl}_\Lambda(G(\Gamma))$ for a maximally $L_\Lambda$-consistent set $\Gamma$,
then $\Box \varphi \in \Gamma$. -/
theorem reflection_full {K : Type u} {Λ : Set ModalPrinciple} (Γ : MCS K Λ) (φ : Formula K)
    (h : φ ∈ fullCl Λ (canonicalGen Γ)) : φ.box ∈ Γ.1 := by
  rcases mem_fullCl_iff.mp h with ⟨n, hn⟩
  exact Γ.2.mem_of_derives (fullStage_derives_box Γ n hn)

/-- Exact characterization of membership in $\mathrm{cl}_\Lambda(G(\Gamma))$:
$\varphi \in \mathrm{cl}_\Lambda(G(\Gamma)) \iff \Box \varphi \in \Gamma$. -/
theorem mem_fullCl_canonicalGen_iff {K : Type u} {Λ : Set ModalPrinciple} (Γ : MCS K Λ)
    (φ : Formula K) : φ ∈ fullCl Λ (canonicalGen Γ) ↔ φ.box ∈ Γ.1 :=
  ⟨reflection_full Γ φ, fun h ↦ subset_fullCl (mem_canonicalGen_iff.mpr h)⟩

/-- Truth lemma for the full canonical closure model $\mathcal{M}_\Lambda$:
$\mathcal{M}_\Lambda, \Gamma \models \varphi \iff \varphi \in \Gamma$. -/
theorem truth_lemma_full {K : Type u} {Λ : Set ModalPrinciple} (Γ : MCS K Λ) (φ : Formula K) :
    (canonicalModel K Λ).Satisfies Γ φ ↔ φ ∈ Γ.1 := by
  induction φ with
  | var p => rw [ClosureModel.satisfies_var, mem_canonicalModel_val_iff]
  | top => simp [Γ.2.top_mem]
  | neg ψ ih => rw [ClosureModel.satisfies_neg, ih, Γ.2.neg_mem_iff]
  | imp ψ χ ih₁ ih₂ => rw [ClosureModel.satisfies_imp, ih₁, ih₂, Γ.2.imp_mem_iff]
  | box ψ _ =>
      rw [ClosureModel.satisfies_box, canonicalModel_cl, canonicalModel_gen,
        mem_fullCl_canonicalGen_iff]

/-- The logic of the full canonical model $\mathcal{M}_\Lambda$ coincides with $L_\Lambda$. -/
theorem canonicalModel_logic_eq_logic (K : Type u) (Λ : Set ModalPrinciple) :
    (canonicalModel K Λ).logic = logic Λ := by
  ext φ
  simp only [ClosureModel.mem_logic_iff, ClosureModel.valid_iff, truth_lemma_full]
  rw [← iInter_mcs_eq_logic K Λ, Set.mem_iInter]

/-- Whenever $\mathsf{E} \in \Lambda$, the canonical model $\mathcal{M}_\Lambda$ satisfies the
model-level condition $(\mathsf{E}_{\mathcal{M}})$. -/
theorem canonicalModel_satisfiesModelE {K : Type u} {Λ : Set ModalPrinciple} (hE : .E ∈ Λ) :
    (canonicalModel K Λ).SatisfiesModelE := by
  rw [ClosureModel.satisfiesModelE_iff]
  intro Γ φ ψ hvalid
  have hmem : φ.iff ψ ∈ logic Λ := by
    rw [← canonicalModel_logic_eq_logic K Λ, ClosureModel.mem_logic_iff]
    exact hvalid
  have hbox_iff : φ.box.iff ψ.box ∈ Γ.1 :=
    Γ.2.mem_of_mem_logic (mem_logic_iff.mpr (.re hE (mem_logic_iff.mp hmem)))
  rw [canonicalModel_cl, canonicalModel_gen, mem_fullCl_canonicalGen_iff,
    mem_fullCl_canonicalGen_iff, ← Γ.2.iff_mem_iff]
  exact hbox_iff

/-- Whenever $\mathsf{G} \in \Lambda$, the canonical model $\mathcal{M}_\Lambda$ satisfies the
model-level condition $(\mathsf{G}_{\mathcal{M}})$. -/
theorem canonicalModel_satisfiesModelG {K : Type u} {Λ : Set ModalPrinciple} (hG : .G ∈ Λ) :
    (canonicalModel K Λ).SatisfiesModelG := by
  rw [ClosureModel.satisfiesModelG_iff]
  intro Γ φ hvalid
  have hmem : φ ∈ logic Λ := by
    rw [← canonicalModel_logic_eq_logic K Λ, ClosureModel.mem_logic_iff]
    exact hvalid
  rw [canonicalModel_cl, canonicalModel_gen]
  exact logic_subset_fullCl hG hmem

/-- Canonical frame correspondence lemma: the full canonical frame $\mathcal{F}_\Lambda$ satisfies
every frame property $\mathsf{(X)}$ with $\mathsf{X} \in \Lambda$. -/
theorem corresponding_lemma_full (K : Type u) (Λ : Set ModalPrinciple) :
    (canonicalFrame K Λ).SatisfiesAll Λ := by
  rw [ClosureFrame.satisfiesAll_iff]
  intro X hX
  cases X with
  | E =>
      rw [ClosureFrame.satisfiesProp_E]
      exact (canonicalModel_satisfiesModelE (K := K) hX).satisfiesE
  | G =>
      rw [ClosureFrame.satisfiesProp_G]
      exact (canonicalModel_satisfiesModelG (K := K) hX).satisfiesG
  | M =>
      rw [ClosureFrame.satisfiesProp_M, ClosureFrame.satisfiesM_iff]
      intro Γ φ ψ hand
      rw [canonicalFrame_cl, canonicalFrame_gen] at hand ⊢
      exact ⟨and_left_mem_fullCl hX hand, and_right_mem_fullCl hX hand⟩
  | C =>
      rw [ClosureFrame.satisfiesProp_C, ClosureFrame.satisfiesC_iff]
      intro Γ φ ψ hφ hψ
      rw [canonicalFrame_cl, canonicalFrame_gen] at hφ hψ ⊢
      exact and_mem_fullCl hX hφ hψ
  | N =>
      rw [ClosureFrame.satisfiesProp_N, ClosureFrame.satisfiesN_iff]
      intro Γ
      rw [canonicalFrame_cl, canonicalFrame_gen]
      exact top_mem_fullCl hX
  | K =>
      rw [ClosureFrame.satisfiesProp_K, ClosureFrame.satisfiesK_iff]
      intro Γ φ ψ hφ himp
      rw [canonicalFrame_cl, canonicalFrame_gen] at hφ himp ⊢
      exact imp_mp_mem_fullCl hX hφ himp

/-- Strong completeness of $L_\Lambda$ with respect to the class $\mathbf{CF}_\Lambda$ of closure
frames for arbitrary $\Lambda \subseteq \{\mathsf{E, G, M, C, N, K}\}$:
$\Gamma \models_\Lambda \varphi \implies \Gamma \vdash_\Lambda \varphi$. -/
theorem completeness_full {K : Type u} {Λ : Set ModalPrinciple} {Γ : Set (Formula K)}
    {φ : Formula K} (h : EntailsMod Λ Γ φ) : Derives Λ Γ φ := by
  by_contra hnot
  have hcons := (not_derives_iff_isConsistent_insert_neg Γ φ).mp hnot
  obtain ⟨Δ, hsub, hΔ⟩ := exists_maxConsistent_superset hcons
  let w : MCS K Λ := ⟨Δ, hΔ⟩
  have hwΓ : ((canonicalFrame K Λ).withVal (canonicalModel K Λ).val).SatisfiesSet w Γ := by
    rw [← canonicalModel_toClosureFrame, ClosureFrame.withVal_self, ClosureModel.satisfiesSet_iff]
    intro γ hγ
    exact (truth_lemma_full w γ).mpr (hsub (Set.mem_insert_of_mem φ.neg hγ))
  have hwφ : ((canonicalFrame K Λ).withVal (canonicalModel K Λ).val).Satisfies w φ :=
    (entailsModUniv_iff.mp h) (MCS K Λ) (canonicalFrame K Λ) (corresponding_lemma_full K Λ)
      (canonicalModel K Λ).val w hwΓ
  rw [← canonicalModel_toClosureFrame, ClosureFrame.withVal_self, truth_lemma_full] at hwφ
  have hneg : φ.neg ∈ Δ := hsub (Set.mem_insert φ.neg Γ)
  exact (hΔ.neg_mem_iff φ).mp hneg hwφ

/-- Soundness and strong completeness of $L_\Lambda$ with respect to $\mathbf{CF}_\Lambda$:
$\Gamma \vdash_\Lambda \varphi \iff \Gamma \models_\Lambda \varphi$. -/
theorem derives_iff_entailsMod {K : Type u} {Λ : Set ModalPrinciple} {Γ : Set (Formula K)}
    {φ : Formula K} : Derives Λ Γ φ ↔ EntailsMod Λ Γ φ :=
  ⟨soundness_closure_frame, completeness_full⟩

/-! ### Section 4: Equivalence of Frame-Level and Model-Level Conditions -/

/-- The logic $\mathsf{Log}(\mathbf{CM}_\Lambda)$ of all closure models satisfying the frame-level
conditions in $\Lambda$ coincides with $L_\Lambda$. -/
theorem logicOfClosureModels_toModelCondition_eq_logic {K : Type u} (Λ : Set ModalPrinciple) :
    logicOfClosureModels (K := K) (ModalPrinciple.toModelCondition '' Λ) = logic Λ := by
  apply Set.Subset.antisymm
  · intro φ hφ
    have hcanon : (canonicalModel K Λ).SatisfiesAllCond
        (ModalPrinciple.toModelCondition '' Λ) := by
      rw [ClosureModel.satisfiesAllCond_iff]
      rintro _ ⟨X, hX, rfl⟩
      rw [ClosureModel.satisfiesCond_toModelCondition]
      exact (ClosureFrame.satisfiesAll_iff.mp (corresponding_lemma_full K Λ)) X hX
    have hval : (canonicalModel K Λ).Valid φ :=
      (mem_logicOfClosureModelsUniv_iff.mp hφ) (MCS K Λ) (canonicalModel K Λ) hcanon
    rw [← canonicalModel_logic_eq_logic K Λ, ClosureModel.mem_logic_iff]
    exact hval
  · intro φ hφ
    rw [mem_logicOfClosureModelsUniv_iff]
    intro W M hM
    have hF : M.toClosureFrame.SatisfiesAll Λ := by
      rw [ClosureFrame.satisfiesAll_iff]
      intro X hX
      rw [← ClosureModel.satisfiesCond_toModelCondition]
      exact (ClosureModel.satisfiesAllCond_iff.mp hM) X.toModelCondition ⟨X, hX, rfl⟩
    rw [ClosureModel.valid_iff]
    intro w
    have hw := (ClosureFrame.valid_iff.mp (valid_of_mem_logic hF hφ)) M.val w
    simpa [ClosureFrame.withVal_self] using hw

/-- Replacing the frame-level conditions $\mathsf{(E)}$ and $\mathsf{(G)}$ in $\Lambda \subseteq
\{\mathsf{E, G, M, C, N, K}\}$ by the model-based conditions $(\mathsf{E}_{\mathcal{M}})$ and
$(\mathsf{G}_{\mathcal{M}})$ in $\Lambda' \subseteq \{\mathsf{E}_{\mathcal{M}},
\mathsf{G}_{\mathcal{M}}, \mathsf{M, C, N, K}\}$ leaves the determined logic unchanged:
$\mathsf{Log}(\mathbf{CM}_\Lambda) = L_\Lambda$ and $\mathsf{Log}(\mathbf{CM}_{\Lambda'}) =
L_\Lambda$. -/
theorem logicOfClosureModels_eq_logic {K : Type u} {Λ : Set ModalPrinciple}
    {Λ' : Set ModelCondition}
    (hΛ' : Λ' ⊆ {.EM, .GM, .M, .C, .N, .K})
    (hE : .E ∈ Λ ↔ .EM ∈ Λ')
    (hG : .G ∈ Λ ↔ .GM ∈ Λ')
    (hax : ∀ X ∈ axiomPrinciples, X ∈ Λ ↔ X.toModelCondition ∈ Λ') :
    logicOfClosureModels (K := K) (ModalPrinciple.toModelCondition '' Λ) = logic Λ ∧
      logicOfClosureModels (K := K) Λ' = logic Λ := by
  refine ⟨logicOfClosureModels_toModelCondition_eq_logic Λ, Set.Subset.antisymm ?_ ?_⟩
  · intro φ hφ
    have hcanon : (canonicalModel K Λ).SatisfiesAllCond Λ' := by
      rw [ClosureModel.satisfiesAllCond_iff]
      intro Y hY
      rcases hΛ' hY with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [ClosureModel.satisfiesCond_EM]
        exact canonicalModel_satisfiesModelE (hE.mpr hY)
      · rw [ClosureModel.satisfiesCond_GM]
        exact canonicalModel_satisfiesModelG (hG.mpr hY)
      · rw [ClosureModel.satisfiesCond_M, canonicalModel_toClosureFrame,
          ← ClosureFrame.satisfiesProp_M]
        exact (ClosureFrame.satisfiesAll_iff.mp (corresponding_lemma_full K Λ)) .M
          ((hax .M (by simp [axiomPrinciples_def])).mpr
            (ModalPrinciple.toModelCondition_M.symm ▸ hY))
      · rw [ClosureModel.satisfiesCond_C, canonicalModel_toClosureFrame,
          ← ClosureFrame.satisfiesProp_C]
        exact (ClosureFrame.satisfiesAll_iff.mp (corresponding_lemma_full K Λ)) .C
          ((hax .C (by simp [axiomPrinciples_def])).mpr
            (ModalPrinciple.toModelCondition_C.symm ▸ hY))
      · rw [ClosureModel.satisfiesCond_N, canonicalModel_toClosureFrame,
          ← ClosureFrame.satisfiesProp_N]
        exact (ClosureFrame.satisfiesAll_iff.mp (corresponding_lemma_full K Λ)) .N
          ((hax .N (by simp [axiomPrinciples_def])).mpr
            (ModalPrinciple.toModelCondition_N.symm ▸ hY))
      · rw [ClosureModel.satisfiesCond_K, canonicalModel_toClosureFrame,
          ← ClosureFrame.satisfiesProp_K]
        exact (ClosureFrame.satisfiesAll_iff.mp (corresponding_lemma_full K Λ)) .K
          ((hax .K (by simp [axiomPrinciples_def])).mpr
            (ModalPrinciple.toModelCondition_K.symm ▸ hY))
    have hval : (canonicalModel K Λ).Valid φ :=
      (mem_logicOfClosureModelsUniv_iff.mp hφ) (MCS K Λ) (canonicalModel K Λ) hcanon
    rw [← canonicalModel_logic_eq_logic K Λ, ClosureModel.mem_logic_iff]
    exact hval
  · intro φ hφ
    rw [mem_logicOfClosureModelsUniv_iff]
    intro W M hM
    have hF : M.toClosureFrame.SatisfiesAll Λ := by
      rw [ClosureFrame.satisfiesAll_iff]
      intro X hX
      cases X with
      | E =>
          rw [ClosureFrame.satisfiesProp_E]
          exact ((ClosureModel.satisfiesCond_EM M).mp
            ((ClosureModel.satisfiesAllCond_iff.mp hM) .EM (hE.mp hX))).satisfiesE
      | G =>
          rw [ClosureFrame.satisfiesProp_G]
          exact ((ClosureModel.satisfiesCond_GM M).mp
            ((ClosureModel.satisfiesAllCond_iff.mp hM) .GM (hG.mp hX))).satisfiesG
      | M | C | N | K =>
          rw [← ClosureModel.satisfiesCond_toModelCondition]
          exact (ClosureModel.satisfiesAllCond_iff.mp hM) _
            ((hax _ (by simp [axiomPrinciples_def])).mp hX)
    rw [ClosureModel.valid_iff]
    intro w
    have hw := (ClosureFrame.valid_iff.mp (valid_of_mem_logic hF hφ)) M.val w
    simpa [ClosureFrame.withVal_self] using hw

/-- Direct equality $\mathsf{Log}(\mathbf{CM}_\Lambda) = \mathsf{Log}(\mathbf{CM}_{\Lambda'})$
under matching frame-level and model-level condition sets. -/
theorem logicOfClosureModels_toModelCondition_eq {K : Type u} {Λ : Set ModalPrinciple}
    {Λ' : Set ModelCondition}
    (hΛ' : Λ' ⊆ {.EM, .GM, .M, .C, .N, .K})
    (hE : .E ∈ Λ ↔ .EM ∈ Λ')
    (hG : .G ∈ Λ ↔ .GM ∈ Λ')
    (hax : ∀ X ∈ axiomPrinciples, X ∈ Λ ↔ X.toModelCondition ∈ Λ') :
    logicOfClosureModels (K := K) (ModalPrinciple.toModelCondition '' Λ) =
      logicOfClosureModels (K := K) Λ' := by
  have ⟨h₁, h₂⟩ := logicOfClosureModels_eq_logic (K := K) hΛ' hE hG hax
  exact h₁.trans h₂.symm

end Papers.arxiv_2610_01433
