module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Baptiste Joinet, Carlos Olarte,
   "Collusion Relations and their Applications to Balance Theory", arXiv:2605.01843 (v2),
   https://arxiv.org/abs/2605.01843, DOI: https://doi.org/10.4204/EPTCS.449.10. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01843.Relations
public import PaperLib.Combinatorics.SignedGraph.Basic

/-!
# Bidirectional Multi-Modal Semantics and Geometric Implications

Formalization of the bidirectional multi-modal language, Kripke semantics, frame characterization
of collusive relations (Theorem `\label{th:modal:char}`), and first-order geometric implications
from Section 5 (`\label{sec:modal}`, `arxiv.tex` lines 1623–1760)
of Joinet and Olarte, *Collusion Relations and their Applications to Balance Theory*
(`arXiv:2605.01843`).

## Main declarations

- `Papers.arxiv_2605_01843.BiModalFormula`, `BiModalFormula.Satisfies`,
  `BiModalFormula.ValidInModel`, `BiModalFormula.ValidOnFrame`: bidirectional multi-modal syntax
  and Kripke semantics with forward (`rbox`, `rdia`) and backward (`lbox`, `ldia`) modalities.
- `Papers.arxiv_2605_01843.axiomC`, `Papers.arxiv_2605_01843.axiomCContr`,
  `isCollusive_iff_validOnFrame_axiomC_var`, `isCollusive_iff_forall_validOnFrame_axiomC`:
  modal frame correspondence for collusive relations.
- `Papers.arxiv_2605_01843.GeomImplication`, `GeomImplication.ValidOnFrame`: first-order
  relational geometric implications covering reflexivity, irreflexivity, symmetry, transitivity,
  anti-transitivity, totality, surjectivity, non-overlapping, collective connectedness, and all
  quadrangular shapes $Q_1$–$Q_8$.

## Source correspondence

- `arxiv.tex`, Section 5:
  - Bidirectional Kripke semantics and `\label{th:modal:char}`: `BiModalFormula`,
    `BiModalFormula.Satisfies`, `BiModalFormula.ValidOnFrame`, `axiomC`, `axiomCContr`,
    `isCollusive_iff_validOnFrame_axiomC_var`, `isCollusive_iff_forall_validOnFrame_axiomC`.
  - Geometric implications observation: `GeomImplication` and frame correspondence theorems.

## Formalization Notes

None in this module (Section 5 Figure `\label{fig:K}` errata are formalized in
`Papers/arxiv_2605_01843/ModalLiteralErrata.lean` and re-exported by
`Papers/arxiv_2605_01843/ModalCalculus.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2605_01843

open scoped SetRel

section BiModalSyntaxAndSemantics

/-- Formulas of bidirectional multi-modal propositional logic indexed by modality labels `ι` and
propositional variables `K`. -/
inductive BiModalFormula (ι : Type*) (K : Type*)
  | var (k : K)
  | bot
  | neg (φ : BiModalFormula ι K)
  | and (φ ψ : BiModalFormula ι K)
  | or (φ ψ : BiModalFormula ι K)
  | imp (φ ψ : BiModalFormula ι K)
  | rbox (i : ι) (φ : BiModalFormula ι K)
  | rdia (i : ι) (φ : BiModalFormula ι K)
  | lbox (i : ι) (φ : BiModalFormula ι K)
  | ldia (i : ι) (φ : BiModalFormula ι K)
  deriving DecidableEq

namespace BiModalFormula

/-- Structural formula size used as outer measure in cut elimination. -/
@[simp, grind =]
def size {ι K : Type*} : BiModalFormula ι K → ℕ
  | .var _ => 1
  | .bot => 1
  | .neg φ => φ.size + 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .or φ ψ => φ.size + ψ.size + 1
  | .imp φ ψ => φ.size + ψ.size + 1
  | .rbox _ φ => φ.size + 1
  | .rdia _ φ => φ.size + 1
  | .lbox _ φ => φ.size + 1
  | .ldia _ φ => φ.size + 1

/-- Every formula has strictly positive structural size. -/
theorem size_pos {ι K : Type*} (φ : BiModalFormula ι K) : 0 < φ.size := by
  cases φ <;> simp

/-- Forward box modality for unimodal frames (`ι = PUnit`). -/
def rbox1 {K : Type*} (φ : BiModalFormula PUnit K) : BiModalFormula PUnit K := .rbox () φ

/-- Forward diamond modality for unimodal frames (`ι = PUnit`). -/
def rdia1 {K : Type*} (φ : BiModalFormula PUnit K) : BiModalFormula PUnit K := .rdia () φ

/-- Backward box modality for unimodal frames (`ι = PUnit`). -/
def lbox1 {K : Type*} (φ : BiModalFormula PUnit K) : BiModalFormula PUnit K := .lbox () φ

/-- Backward diamond modality for unimodal frames (`ι = PUnit`). -/
def ldia1 {K : Type*} (φ : BiModalFormula PUnit K) : BiModalFormula PUnit K := .ldia () φ

/-- Positive forward diamond modality $\meddiamondplus$ for signed frames (`ι = Graph.Sign`). -/
def dplus {K : Type*} (φ : BiModalFormula Graph.Sign K) : BiModalFormula Graph.Sign K :=
  .rdia .pos φ

/-- Negative forward diamond modality $\meddiamondminus$ for signed frames (`ι = Graph.Sign`). -/
def dminus {K : Type*} (φ : BiModalFormula Graph.Sign K) : BiModalFormula Graph.Sign K :=
  .rdia .neg φ

/-- Positive forward box modality for signed frames (`ι = Graph.Sign`). -/
def bplus {K : Type*} (φ : BiModalFormula Graph.Sign K) : BiModalFormula Graph.Sign K :=
  .rbox .pos φ

/-- Negative forward box modality for signed frames (`ι = Graph.Sign`). -/
def bminus {K : Type*} (φ : BiModalFormula Graph.Sign K) : BiModalFormula Graph.Sign K :=
  .rbox .neg φ

lemma rbox1_def {K : Type*} (φ : BiModalFormula PUnit K) : rbox1 φ = .rbox () φ := rfl
lemma rdia1_def {K : Type*} (φ : BiModalFormula PUnit K) : rdia1 φ = .rdia () φ := rfl
lemma lbox1_def {K : Type*} (φ : BiModalFormula PUnit K) : lbox1 φ = .lbox () φ := rfl
lemma ldia1_def {K : Type*} (φ : BiModalFormula PUnit K) : ldia1 φ = .ldia () φ := rfl
lemma dplus_def {K : Type*} (φ : BiModalFormula Graph.Sign K) : dplus φ = .rdia .pos φ := rfl
lemma dminus_def {K : Type*} (φ : BiModalFormula Graph.Sign K) : dminus φ = .rdia .neg φ := rfl
lemma bplus_def {K : Type*} (φ : BiModalFormula Graph.Sign K) : bplus φ = .rbox .pos φ := rfl
lemma bminus_def {K : Type*} (φ : BiModalFormula Graph.Sign K) : bminus φ = .rbox .neg φ := rfl

/-- Tarskian Kripke satisfaction of a bidirectional multi-modal formula at world `x : X`. -/
def Satisfies {ι K X : Type*} (R : ι → SetRel X X) (V : K → Set X) (x : X) :
    BiModalFormula ι K → Prop
  | .var k => x ∈ V k
  | .bot => False
  | .neg φ => ¬ φ.Satisfies R V x
  | .and φ ψ => φ.Satisfies R V x ∧ ψ.Satisfies R V x
  | .or φ ψ => φ.Satisfies R V x ∨ ψ.Satisfies R V x
  | .imp φ ψ => φ.Satisfies R V x → ψ.Satisfies R V x
  | .rbox i φ => ∀ y : X, (x, y) ∈ R i → φ.Satisfies R V y
  | .rdia i φ => ∃ y : X, (x, y) ∈ R i ∧ φ.Satisfies R V y
  | .lbox i φ => ∀ y : X, (y, x) ∈ R i → φ.Satisfies R V y
  | .ldia i φ => ∃ y : X, (y, x) ∈ R i ∧ φ.Satisfies R V y

section SatisfiesSimp

variable {ι K X : Type*} {R : ι → SetRel X X} {V : K → Set X} {x : X}

@[simp, grind =] theorem satisfies_var {k : K} :
    (BiModalFormula.var k : BiModalFormula ι K).Satisfies R V x ↔ x ∈ V k := Iff.rfl

@[simp, grind =] theorem satisfies_bot :
    (BiModalFormula.bot : BiModalFormula ι K).Satisfies R V x ↔ False := Iff.rfl

@[simp, grind =] theorem satisfies_neg {φ : BiModalFormula ι K} :
    φ.neg.Satisfies R V x ↔ ¬ φ.Satisfies R V x := Iff.rfl

@[simp, grind =] theorem satisfies_and {φ ψ : BiModalFormula ι K} :
    (φ.and ψ).Satisfies R V x ↔ φ.Satisfies R V x ∧ ψ.Satisfies R V x := Iff.rfl

@[simp, grind =] theorem satisfies_or {φ ψ : BiModalFormula ι K} :
    (φ.or ψ).Satisfies R V x ↔ φ.Satisfies R V x ∨ ψ.Satisfies R V x := Iff.rfl

@[simp, grind =] theorem satisfies_imp {φ ψ : BiModalFormula ι K} :
    (φ.imp ψ).Satisfies R V x ↔ (φ.Satisfies R V x → ψ.Satisfies R V x) := Iff.rfl

@[simp, grind =] theorem satisfies_rbox {i : ι} {φ : BiModalFormula ι K} :
    (φ.rbox i).Satisfies R V x ↔ ∀ y : X, (x, y) ∈ R i → φ.Satisfies R V y := Iff.rfl

@[simp, grind =] theorem satisfies_rdia {i : ι} {φ : BiModalFormula ι K} :
    (φ.rdia i).Satisfies R V x ↔ ∃ y : X, (x, y) ∈ R i ∧ φ.Satisfies R V y := Iff.rfl

@[simp, grind =] theorem satisfies_lbox {i : ι} {φ : BiModalFormula ι K} :
    (φ.lbox i).Satisfies R V x ↔ ∀ y : X, (y, x) ∈ R i → φ.Satisfies R V y := Iff.rfl

@[simp, grind =] theorem satisfies_ldia {i : ι} {φ : BiModalFormula ι K} :
    (φ.ldia i).Satisfies R V x ↔ ∃ y : X, (y, x) ∈ R i ∧ φ.Satisfies R V y := Iff.rfl

@[simp] theorem satisfies_rbox1 {R₁ : PUnit → SetRel X X} {V : K → Set X} {x : X}
    {φ : BiModalFormula PUnit K} :
    φ.rbox1.Satisfies R₁ V x ↔ ∀ y : X, (x, y) ∈ R₁ () → φ.Satisfies R₁ V y := Iff.rfl

@[simp] theorem satisfies_rdia1 {R₁ : PUnit → SetRel X X} {V : K → Set X} {x : X}
    {φ : BiModalFormula PUnit K} :
    φ.rdia1.Satisfies R₁ V x ↔ ∃ y : X, (x, y) ∈ R₁ () ∧ φ.Satisfies R₁ V y := Iff.rfl

@[simp] theorem satisfies_lbox1 {R₁ : PUnit → SetRel X X} {V : K → Set X} {x : X}
    {φ : BiModalFormula PUnit K} :
    φ.lbox1.Satisfies R₁ V x ↔ ∀ y : X, (y, x) ∈ R₁ () → φ.Satisfies R₁ V y := Iff.rfl

@[simp] theorem satisfies_ldia1 {R₁ : PUnit → SetRel X X} {V : K → Set X} {x : X}
    {φ : BiModalFormula PUnit K} :
    φ.ldia1.Satisfies R₁ V x ↔ ∃ y : X, (y, x) ∈ R₁ () ∧ φ.Satisfies R₁ V y := Iff.rfl

@[simp] theorem satisfies_dplus {Rs : Graph.Sign → SetRel X X} {V : K → Set X} {x : X}
    {φ : BiModalFormula Graph.Sign K} :
    φ.dplus.Satisfies Rs V x ↔ ∃ y : X, (x, y) ∈ Rs .pos ∧ φ.Satisfies Rs V y := Iff.rfl

@[simp] theorem satisfies_dminus {Rs : Graph.Sign → SetRel X X} {V : K → Set X} {x : X}
    {φ : BiModalFormula Graph.Sign K} :
    φ.dminus.Satisfies Rs V x ↔ ∃ y : X, (x, y) ∈ Rs .neg ∧ φ.Satisfies Rs V y := Iff.rfl

@[simp] theorem satisfies_bplus {Rs : Graph.Sign → SetRel X X} {V : K → Set X} {x : X}
    {φ : BiModalFormula Graph.Sign K} :
    φ.bplus.Satisfies Rs V x ↔ ∀ y : X, (x, y) ∈ Rs .pos → φ.Satisfies Rs V y := Iff.rfl

@[simp] theorem satisfies_bminus {Rs : Graph.Sign → SetRel X X} {V : K → Set X} {x : X}
    {φ : BiModalFormula Graph.Sign K} :
    φ.bminus.Satisfies Rs V x ↔ ∀ y : X, (x, y) ∈ Rs .neg → φ.Satisfies Rs V y := Iff.rfl

end SatisfiesSimp

/-- Model validity of a bidirectional multi-modal formula across all worlds of `X`. -/
def ValidInModel {ι K X : Type*} (R : ι → SetRel X X) (V : K → Set X)
    (φ : BiModalFormula ι K) : Prop :=
  ∀ x : X, φ.Satisfies R V x

lemma validInModel_def {ι K X : Type*} (R : ι → SetRel X X) (V : K → Set X)
    (φ : BiModalFormula ι K) :
    φ.ValidInModel R V = ∀ x : X, φ.Satisfies R V x := rfl

@[simp, grind =] theorem validInModel_iff {ι K X : Type*} {R : ι → SetRel X X} {V : K → Set X}
    {φ : BiModalFormula ι K} :
    φ.ValidInModel R V ↔ ∀ x : X, φ.Satisfies R V x := Iff.rfl

/-- Frame validity of a bidirectional multi-modal formula on a multi-relational frame `(X, R)`. -/
def ValidOnFrame {ι K X : Type*} (R : ι → SetRel X X) (φ : BiModalFormula ι K) : Prop :=
  ∀ (V : K → Set X) (x : X), φ.Satisfies R V x

lemma validOnFrame_def {ι K X : Type*} (R : ι → SetRel X X) (φ : BiModalFormula ι K) :
    φ.ValidOnFrame R = ∀ (V : K → Set X) (x : X), φ.Satisfies R V x := rfl

@[simp, grind =] theorem validOnFrame_iff {ι K X : Type*} {R : ι → SetRel X X}
    {φ : BiModalFormula ι K} :
    φ.ValidOnFrame R ↔ ∀ (V : K → Set X) (x : X), φ.Satisfies R V x := Iff.rfl

end BiModalFormula

section ModalCharacterization

/-- Axiom scheme $\mathbf{C}$ characterizing collusive relations:
$\RDIAM \LDIAM \RBOX A \Rightarrow \RBOX A$. -/
def axiomC {K : Type*} (A : BiModalFormula PUnit K) : BiModalFormula PUnit K :=
  A.rbox1.ldia1.rdia1.imp A.rbox1

/-- Contrapositive form of axiom scheme $\mathbf{C}$:
$\RDIAM A \Rightarrow \RBOX \LBOX \RDIAM A$. -/
def axiomCContr {K : Type*} (A : BiModalFormula PUnit K) : BiModalFormula PUnit K :=
  A.rdia1.imp A.rdia1.lbox1.rbox1

lemma axiomC_def {K : Type*} (A : BiModalFormula PUnit K) :
    axiomC A = A.rbox1.ldia1.rdia1.imp A.rbox1 := rfl

lemma axiomCContr_def {K : Type*} (A : BiModalFormula PUnit K) :
    axiomCContr A = A.rdia1.imp A.rdia1.lbox1.rbox1 := rfl

/-- Soundness of `axiomC` on every collusive frame `(X, R)`. -/
theorem validOnFrame_axiomC_of_isCollusive {X K : Type*} {R : SetRel X X}
    (hR : IsCollusive R) (A : BiModalFormula PUnit K) :
    (axiomC A).ValidOnFrame (fun _ ↦ R) := by
  intro V x h w hxw
  simp only [BiModalFormula.satisfies_rdia1, BiModalFormula.satisfies_ldia1,
    BiModalFormula.satisfies_rbox1] at h
  obtain ⟨y, hxy, z, hzy, hz⟩ := h
  exact hz w (hR hxy hxw hzy)

/-- Soundness of `axiomCContr` on every collusive frame `(X, R)`. -/
theorem validOnFrame_axiomCContr_of_isCollusive {X K : Type*} {R : SetRel X X}
    (hR : IsCollusive R) (A : BiModalFormula PUnit K) :
    (axiomCContr A).ValidOnFrame (fun _ ↦ R) := by
  intro V x h y hxy z hzy
  simp only [BiModalFormula.satisfies_rdia1] at h ⊢
  obtain ⟨w, hxw, hw⟩ := h
  exact ⟨w, hR hxy hxw hzy, hw⟩

/-- Modal characterization at propositional variable `k`: $R$ is collusive iff `axiomC (var k)`
is valid on `(X, R)`. -/
theorem isCollusive_iff_validOnFrame_axiomC_var {X K : Type*} (k : K) {R : SetRel X X} :
    IsCollusive R ↔ (axiomC (BiModalFormula.var k)).ValidOnFrame (fun _ ↦ R) := by
  refine ⟨fun hR ↦ validOnFrame_axiomC_of_isCollusive hR _, fun h x y z w hxy hxz hwy ↦ ?_⟩
  have hx := h (fun _ ↦ R.succ w) x
  simp only [axiomC, BiModalFormula.satisfies_imp, BiModalFormula.satisfies_rdia1,
    BiModalFormula.satisfies_ldia1, BiModalFormula.satisfies_rbox1,
    BiModalFormula.satisfies_var, SetRel.mem_succ_iff] at hx
  exact hx ⟨y, hxy, w, hwy, fun _ hu ↦ hu⟩ z hxz

/-- Schematic modal characterization: $R$ is collusive iff every instance of `axiomC` is valid
on `(X, R)` (requires an inhabited variable type `K` via `k : K`; `X` is arbitrary). -/
theorem isCollusive_iff_forall_validOnFrame_axiomC {X K : Type*} (k : K) {R : SetRel X X} :
    IsCollusive R ↔ ∀ A : BiModalFormula PUnit K, (axiomC A).ValidOnFrame (fun _ ↦ R) :=
  ⟨fun hR A ↦ validOnFrame_axiomC_of_isCollusive hR A,
    fun h ↦ (isCollusive_iff_validOnFrame_axiomC_var k).mpr (h (.var k))⟩

/-- Contrapositive modal characterization at variable `k`. -/
theorem isCollusive_iff_validOnFrame_axiomCContr_var {X K : Type*} (k : K) {R : SetRel X X} :
    IsCollusive R ↔ (axiomCContr (BiModalFormula.var k)).ValidOnFrame (fun _ ↦ R) := by
  refine ⟨fun hR ↦ validOnFrame_axiomCContr_of_isCollusive hR _, fun h x y z w hxy hxz hwy ↦ ?_⟩
  have hx := h (fun _ ↦ {z}) x
  simp only [axiomCContr, BiModalFormula.satisfies_imp, BiModalFormula.satisfies_rbox1,
    BiModalFormula.satisfies_lbox1, BiModalFormula.satisfies_rdia1,
    BiModalFormula.satisfies_var, Set.mem_singleton_iff] at hx
  obtain ⟨u, hwu, rfl⟩ := hx ⟨z, hxz, rfl⟩ y hxy w hwy
  exact hwu

/-- Schematic contrapositive modal characterization over inhabited `K`. -/
theorem isCollusive_iff_forall_validOnFrame_axiomCContr {X K : Type*} (k : K) {R : SetRel X X} :
    IsCollusive R ↔ ∀ A : BiModalFormula PUnit K, (axiomCContr A).ValidOnFrame (fun _ ↦ R) :=
  ⟨fun hR A ↦ validOnFrame_axiomCContr_of_isCollusive hR A,
    fun h ↦ (isCollusive_iff_validOnFrame_axiomCContr_var k).mpr (h (.var k))⟩

end ModalCharacterization

end BiModalSyntaxAndSemantics

section GeometricImplications

/-- First-order relational geometric implication over relation symbols `ι`:
universal relational atoms `antecedents` imply a finite disjunction of existentially quantified
relational conjunctions `consequents`, where `Sum.inl` denotes universal variables and `Sum.inr`
denotes existential variables. -/
structure GeomImplication (ι : Type*) where
  /-- Universal antecedent relational atoms `(x, i, y)`. -/
  antecedents : List (ℕ × ι × ℕ)
  /-- Disjunction of existentially quantified consequent atom conjunctions. -/
  consequents : List (List ((ℕ ⊕ ℕ) × ι × (ℕ ⊕ ℕ)))

namespace GeomImplication

/-- Frame validity of a `GeomImplication` on a multi-relational frame `(X, R)`. -/
def ValidOnFrame {ι X : Type*} (R : ι → SetRel X X) (g : GeomImplication ι) : Prop :=
  ∀ ρ : ℕ → X,
    (∀ a ∈ g.antecedents, (ρ a.1, ρ a.2.2) ∈ R a.2.1) →
    ∃ d ∈ g.consequents, ∃ σ : ℕ → X,
      ∀ a ∈ d, (Sum.elim ρ σ a.1, Sum.elim ρ σ a.2.2) ∈ R a.2.1

lemma validOnFrame_def {ι X : Type*} (R : ι → SetRel X X) (g : GeomImplication ι) :
    g.ValidOnFrame R =
      ∀ ρ : ℕ → X,
        (∀ a ∈ g.antecedents, (ρ a.1, ρ a.2.2) ∈ R a.2.1) →
        ∃ d ∈ g.consequents, ∃ σ : ℕ → X,
          ∀ a ∈ d, (Sum.elim ρ σ a.1, Sum.elim ρ σ a.2.2) ∈ R a.2.1 := rfl

/-- Directed relational atom encoding `EdgeDir` between labels `a` and `b`. -/
def edgeAtom {ι : Type*} (i : ι) (d : EdgeDir) (a b : ℕ) : ℕ × ι × ℕ :=
  match d with | .forward => (a, i, b) | .backward => (b, i, a)

/-- Lift a universal relational atom to the consequent variable space `ℕ ⊕ ℕ`. -/
def liftAtom {ι : Type*} (a : ℕ × ι × ℕ) : (ℕ ⊕ ℕ) × ι × (ℕ ⊕ ℕ) :=
  (.inl a.1, a.2.1, .inl a.2.2)

/-- Geometric implication expressing reflexivity of `R i`. -/
def refl {ι : Type*} (i : ι) : GeomImplication ι := ⟨[], [[(.inl 0, i, .inl 0)]]⟩

/-- Geometric implication expressing irreflexivity of `R i`. -/
def irrefl {ι : Type*} (i : ι) : GeomImplication ι := ⟨[(0, i, 0)], []⟩

/-- Geometric implication expressing symmetry of `R i`. -/
def symm {ι : Type*} (i : ι) : GeomImplication ι := ⟨[(0, i, 1)], [[(.inl 1, i, .inl 0)]]⟩

/-- Geometric implication expressing transitivity of `R i`. -/
def trans {ι : Type*} (i : ι) : GeomImplication ι :=
  ⟨[(0, i, 1), (1, i, 2)], [[(.inl 0, i, .inl 2)]]⟩

/-- Geometric implication expressing anti-transitivity of `R i`. -/
def antitrans {ι : Type*} (i : ι) : GeomImplication ι := ⟨[(0, i, 1), (1, i, 2), (0, i, 2)], []⟩

/-- Geometric implication expressing totality (seriality) of `R i`. -/
def total {ι : Type*} (i : ι) : GeomImplication ι := ⟨[], [[(.inl 0, i, .inr 0)]]⟩

/-- Geometric implication expressing surjectivity of `R i`. -/
def surj {ι : Type*} (i : ι) : GeomImplication ι := ⟨[], [[(.inr 0, i, .inl 0)]]⟩

/-- Geometric implication expressing non-overlapping (disjointness) of `R i` and `R j`. -/
def nover {ι : Type*} (i j : ι) : GeomImplication ι := ⟨[(0, i, 1), (0, j, 1)], []⟩

/-- Geometric implication expressing collective connectedness of `R i` and `R j`. -/
def cc {ι : Type*} (i j : ι) : GeomImplication ι :=
  ⟨[], [[(.inl 0, i, .inl 1)], [(.inl 0, j, .inl 1)]]⟩

/-- Geometric implication expressing an arbitrary quadrangular shape `s` on `R i`. -/
def quadrangular {ι : Type*} (s : QuadrangularShape) (i : ι) : GeomImplication ι :=
  ⟨[edgeAtom i s.dir12 0 1, edgeAtom i s.dir13 0 2, edgeAtom i s.dir24 1 3],
   [[liftAtom (edgeAtom i s.dir34 2 3)]]⟩

private lemma edgeAtom_iff {ι X : Type*} (R : ι → SetRel X X) (i : ι) (d : EdgeDir)
    (a b : ℕ) (ρ : ℕ → X) :
    (ρ (edgeAtom i d a b).1, ρ (edgeAtom i d a b).2.2) ∈ R (edgeAtom i d a b).2.1 ↔
      orientedRel (R i) d (ρ a) (ρ b) := by
  cases d <;> rfl

/-- Frame validity of `refl i` is equivalent to reflexivity of `R i`. -/
theorem refl_validOnFrame_iff {ι X : Type*} {R : ι → SetRel X X} {i : ι} :
    (refl i).ValidOnFrame R ↔ (R i).IsRefl := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun h ρ _ ↦ ?_⟩
  · obtain ⟨_, hmem, σ, ha⟩ := h (fun _ ↦ x) (by simp [refl])
    simp only [refl, List.mem_singleton] at hmem; subst hmem
    exact ha (.inl 0, i, .inl 0) (by simp)
  · exact ⟨[(.inl 0, i, .inl 0)], by simp [refl], ρ, fun _ ha ↦ by
      simp only [List.mem_singleton] at ha; subst ha; exact h.refl _⟩

/-- Frame validity of `irrefl i` is equivalent to irreflexivity of `R i`. -/
theorem irrefl_validOnFrame_iff {ι X : Type*} {R : ι → SetRel X X} {i : ι} :
    (irrefl i).ValidOnFrame R ↔ (R i).IsIrrefl := by
  refine ⟨fun h ↦ ⟨fun x hx ↦ ?_⟩, fun h ρ hρ ↦ ?_⟩
  · obtain ⟨_, hmem, _⟩ := h (fun _ ↦ x) (fun _ ha ↦ by
      simp only [irrefl, List.mem_singleton] at ha; subst ha; exact hx)
    simp [irrefl] at hmem
  · exact False.elim (h.irrefl (ρ 0) (hρ (0, i, 0) (by simp [irrefl])))

/-- Frame validity of `symm i` is equivalent to symmetry of `R i`. -/
theorem symm_validOnFrame_iff {ι X : Type*} {R : ι → SetRel X X} {i : ι} :
    (symm i).ValidOnFrame R ↔ (R i).IsSymm := by
  refine ⟨fun h ↦ ⟨fun x y hxy ↦ ?_⟩, fun h ρ hρ ↦ ?_⟩
  · obtain ⟨_, hmem, σ, ha⟩ := h (fun n ↦ if n = 0 then x else y) (fun _ ha ↦ by
      simp only [symm, List.mem_singleton] at ha; subst ha; exact hxy)
    simp only [symm, List.mem_singleton] at hmem; subst hmem
    exact ha (.inl 1, i, .inl 0) (by simp)
  · exact ⟨[(.inl 1, i, .inl 0)], by simp [symm], ρ, fun _ ha ↦ by
      simp only [List.mem_singleton] at ha; subst ha
      exact (R i).symm (hρ (0, i, 1) (by simp [symm]))⟩

/-- Frame validity of `trans i` is equivalent to transitivity of `R i`. -/
theorem trans_validOnFrame_iff {ι X : Type*} {R : ι → SetRel X X} {i : ι} :
    (trans i).ValidOnFrame R ↔ (R i).IsTrans := by
  refine ⟨fun h ↦ ⟨fun x y z hxy hyz ↦ ?_⟩, fun h ρ hρ ↦ ?_⟩
  · let ρ : ℕ → X := fun n ↦ if n = 0 then x else if n = 1 then y else z
    obtain ⟨_, hmem, σ, ha⟩ := h ρ (fun a ha ↦ by
      simp only [trans, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simpa [ρ])
    simp only [trans, List.mem_singleton] at hmem; subst hmem
    exact ha (.inl 0, i, .inl 2) (by simp)
  · exact ⟨[(.inl 0, i, .inl 2)], by simp [trans], ρ, fun _ ha ↦ by
      simp only [List.mem_singleton] at ha; subst ha
      exact (R i).trans (hρ (0, i, 1) (by simp [trans])) (hρ (1, i, 2) (by simp [trans]))⟩

/-- Frame validity of `antitrans i` is equivalent to anti-transitivity of `R i`. -/
theorem antitrans_validOnFrame_iff {ι X : Type*} {R : ι → SetRel X X} {i : ι} :
    (antitrans i).ValidOnFrame R ↔ IsAntitrans (R i) := by
  refine ⟨fun h x y z hxy hyz hxz ↦ ?_, fun h ρ hρ ↦ ?_⟩
  · let ρ : ℕ → X := fun n ↦ if n = 0 then x else if n = 1 then y else z
    obtain ⟨_, hmem, _⟩ := h ρ (fun a ha ↦ by
      simp only [antitrans, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> simpa [ρ])
    simp [antitrans] at hmem
  · exact False.elim (h (hρ (0, i, 1) (by simp [antitrans]))
      (hρ (1, i, 2) (by simp [antitrans])) (hρ (0, i, 2) (by simp [antitrans])))

/-- Frame validity of `total i` is equivalent to totality (seriality) of `R i`. -/
theorem total_validOnFrame_iff {ι X : Type*} {R : ι → SetRel X X} {i : ι} :
    (total i).ValidOnFrame R ↔ IsTotalRel (R i) := by
  refine ⟨fun h x ↦ ?_, fun h ρ _ ↦ ?_⟩
  · obtain ⟨_, hmem, σ, ha⟩ := h (fun _ ↦ x) (by simp [total])
    simp only [total, List.mem_singleton] at hmem; subst hmem
    exact ⟨σ 0, ha (.inl 0, i, .inr 0) (by simp)⟩
  · obtain ⟨y, hy⟩ := h (ρ 0)
    exact ⟨[(.inl 0, i, .inr 0)], by simp [total], fun _ ↦ y, fun _ ha ↦ by
      simp only [List.mem_singleton] at ha; subst ha; exact hy⟩

/-- Frame validity of `surj i` is equivalent to surjectivity of `R i`. -/
theorem surj_validOnFrame_iff {ι X : Type*} {R : ι → SetRel X X} {i : ι} :
    (surj i).ValidOnFrame R ↔ IsSurjectiveRel (R i) := by
  refine ⟨fun h y ↦ ?_, fun h ρ _ ↦ ?_⟩
  · obtain ⟨_, hmem, σ, ha⟩ := h (fun _ ↦ y) (by simp [surj])
    simp only [surj, List.mem_singleton] at hmem; subst hmem
    exact ⟨σ 0, ha (.inr 0, i, .inl 0) (by simp)⟩
  · obtain ⟨x, hx⟩ := h (ρ 0)
    exact ⟨[(.inr 0, i, .inl 0)], by simp [surj], fun _ ↦ x, fun _ ha ↦ by
      simp only [List.mem_singleton] at ha; subst ha; exact hx⟩

/-- Frame validity of `nover i j` is equivalent to disjointness of `R i` and `R j`. -/
theorem nover_validOnFrame_iff {ι X : Type*} {R : ι → SetRel X X} {i j : ι} :
    (nover i j).ValidOnFrame R ↔ Disjoint (R i) (R j) := by
  constructor
  · intro h
    refine Set.disjoint_left.mpr fun p hpi hpj ↦ ?_
    obtain ⟨_, hmem, _⟩ := h (fun n ↦ if n = 0 then p.1 else p.2) (fun a ha ↦ by
      simp only [nover, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simpa)
    simp [nover] at hmem
  · intro h ρ hρ
    exact False.elim (Set.disjoint_left.mp h
      (hρ (0, i, 1) (by simp [nover])) (hρ (0, j, 1) (by simp [nover])))

/-- Frame validity of `cc i j` is equivalent to collective connectedness of `R i` and `R j`. -/
theorem cc_validOnFrame_iff {ι X : Type*} {R : ι → SetRel X X} {i j : ι} :
    (cc i j).ValidOnFrame R ↔ ∀ x y : X, (x, y) ∈ R i ∨ (x, y) ∈ R j := by
  constructor
  · intro h x y
    obtain ⟨d, hd, σ, ha⟩ := h (fun n ↦ if n = 0 then x else y) (by simp [cc])
    simp only [cc, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact Or.inl (ha (.inl 0, i, .inl 1) (by simp))
    · exact Or.inr (ha (.inl 0, j, .inl 1) (by simp))
  · intro h ρ _
    rcases h (ρ 0) (ρ 1) with hi | hj
    · exact ⟨[(.inl 0, i, .inl 1)], by simp [cc], ρ, fun _ ha ↦ by
        simp only [List.mem_singleton] at ha; subst ha; exact hi⟩
    · exact ⟨[(.inl 0, j, .inl 1)], by simp [cc], ρ, fun _ ha ↦ by
        simp only [List.mem_singleton] at ha; subst ha; exact hj⟩

/-- Frame validity of `quadrangular s i` is equivalent to `IsQuadrangularShape s (R i)`. -/
theorem quadrangular_validOnFrame_iff {ι X : Type*} {R : ι → SetRel X X}
    {s : QuadrangularShape} {i : ι} :
    (quadrangular s i).ValidOnFrame R ↔ IsQuadrangularShape s (R i) := by
  constructor
  · intro h x y z w h12 h13 h24
    let ρ : ℕ → X := fun n ↦ if n = 0 then x else if n = 1 then y else if n = 2 then z else w
    obtain ⟨_, hd, σ, ha⟩ := h ρ (fun a ha ↦ by
      simp only [quadrangular, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> rw [edgeAtom_iff] <;> simpa [ρ])
    simp only [quadrangular, List.mem_singleton] at hd; subst hd
    have h34 := ha (liftAtom (edgeAtom i s.dir34 2 3)) (by simp)
    simp only [liftAtom, Sum.elim_inl] at h34
    rw [edgeAtom_iff] at h34
    simpa [ρ] using h34
  · intro h ρ hρ
    refine ⟨[liftAtom (edgeAtom i s.dir34 2 3)], by simp [quadrangular], ρ, fun _ ha ↦ ?_⟩
    simp only [List.mem_singleton] at ha; subst ha
    simp only [liftAtom, Sum.elim_inl]
    rw [edgeAtom_iff]
    have h12 := (edgeAtom_iff R i s.dir12 0 1 ρ).mp
      (hρ (edgeAtom i s.dir12 0 1) (by simp [quadrangular]))
    have h13 := (edgeAtom_iff R i s.dir13 0 2 ρ).mp
      (hρ (edgeAtom i s.dir13 0 2) (by simp [quadrangular]))
    have h24 := (edgeAtom_iff R i s.dir24 1 3 ρ).mp
      (hρ (edgeAtom i s.dir24 1 3) (by simp [quadrangular]))
    exact h (ρ 0) (ρ 1) (ρ 2) (ρ 3) h12 h13 h24

/-- Confluence ($Q_1$) of `R i` is equivalent to frame validity of `quadrangular q1Shape i`. -/
theorem isConfluent_iff_geom {ι X : Type*} {R : ι → SetRel X X} {i : ι} :
    IsConfluent (R i) ↔ (quadrangular q1Shape i).ValidOnFrame R :=
  (isConfluent_iff_shape (R i)).trans quadrangular_validOnFrame_iff.symm

/-- Co-confluence ($Q_2$) of `R i` is equivalent to frame validity of `quadrangular q2Shape i`. -/
theorem isCoConfluent_iff_geom {ι X : Type*} {R : ι → SetRel X X} {i : ι} :
    IsCoConfluent (R i) ↔ (quadrangular q2Shape i).ValidOnFrame R :=
  (isCoConfluent_iff_shape (R i)).trans quadrangular_validOnFrame_iff.symm

/-- Collusiveness ($Q_3$) of `R i` is equivalent to frame validity of `quadrangular q3Shape i`. -/
theorem isCollusive_iff_geom {ι X : Type*} {R : ι → SetRel X X} {i : ι} :
    IsCollusive (R i) ↔ (quadrangular q3Shape i).ValidOnFrame R :=
  (isCollusive_iff_shape (R i)).trans quadrangular_validOnFrame_iff.symm

/-- Property $Q_4$ of `R i` is equivalent to frame validity of `quadrangular q4Shape i`. -/
theorem isQ4_iff_geom {ι X : Type*} {R : ι → SetRel X X} {i : ι} :
    IsQ4 (R i) ↔ (quadrangular q4Shape i).ValidOnFrame R :=
  (isQ4_iff_shape (R i)).trans quadrangular_validOnFrame_iff.symm

/-- Property $Q_5$ of `R i` is equivalent to frame validity of `quadrangular q5Shape i`. -/
theorem isQ5_iff_geom {ι X : Type*} {R : ι → SetRel X X} {i : ι} :
    IsQ5 (R i) ↔ (quadrangular q5Shape i).ValidOnFrame R :=
  (isQ5_iff_shape (R i)).trans quadrangular_validOnFrame_iff.symm

/-- Property $Q_6$ of `R i` is equivalent to frame validity of `quadrangular q6Shape i`. -/
theorem isQ6_iff_geom {ι X : Type*} {R : ι → SetRel X X} {i : ι} :
    IsQ6 (R i) ↔ (quadrangular q6Shape i).ValidOnFrame R :=
  (isQ6_iff_shape (R i)).trans quadrangular_validOnFrame_iff.symm

/-- Property $Q_7$ of `R i` is equivalent to frame validity of `quadrangular q7Shape i`. -/
theorem isQ7_iff_geom {ι X : Type*} {R : ι → SetRel X X} {i : ι} :
    IsQ7 (R i) ↔ (quadrangular q7Shape i).ValidOnFrame R :=
  (isQ7_iff_shape (R i)).trans quadrangular_validOnFrame_iff.symm

/-- Property $Q_8$ of `R i` is equivalent to frame validity of `quadrangular q8Shape i`. -/
theorem isQ8_iff_geom {ι X : Type*} {R : ι → SetRel X X} {i : ι} :
    IsQ8 (R i) ↔ (quadrangular q8Shape i).ValidOnFrame R :=
  (isQ8_iff_shape (R i)).trans quadrangular_validOnFrame_iff.symm

end GeomImplication

end GeometricImplications

end Papers.arxiv_2605_01843
