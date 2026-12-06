module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kowalski, Katarzyna Słomczyńska,
   "A generic construction of free algebras in varieties of Hilbert algebras and Brouwerian
   semilattices", arXiv:2607.18852v1, https://arxiv.org/abs/2607.18852. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18852.Defs
public import Papers.arxiv_2607_18852.SubtractiveOrderable
public import Papers.arxiv_2607_18852.MastingAndPure
public import Papers.arxiv_2607_18852.AntichainRepresentation

import PaperLib.Order.Lattice.AntichainBirkhoff
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Option

/-!
# Varieties of Bounded Height and Bounded Width (`arXiv:2607.18852v1`)

Formalization of Sections 8.1 and 8.2 of Kowalski and Słomczyńska, *A generic construction of free
algebras in varieties of Hilbert algebras and Brouwerian semilattices* (`arXiv:2607.18852v1`),
over canonical `Mathlib` and `PaperLib` carriers under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `peirceTerm`, `boundedHeightTerm`, `boundedHeightEq`, `varHik`, `cmPosetHeightLe`:
  bounded-height terms $d_k$, equational varieties $\mathsf{Hi}_k$, and height bound on
  $\mathbf{Cm}(\mathbf{A})$.
- `mem_varHik_iff_cmPosetHeightLe`, `boundedHeightTermBr`, `boundedHeightEqBr`, `varBrHk`,
  `mem_varBrHk_iff_cmPosetHeightLe`: characterization of $\mathsf{Hi}_k$ and $\mathsf{Br}_k$ by
  maximal chain length in $\mathbf{Cm}(\mathbf{A})$.
- `boundedWidthQTerm`, `boundedWidthTerm`, `boundedWidthTermBr`, `boundedWidthEq`,
  `boundedWidthEqBr`, `varHbk`, `varBrBk`, `cmPosetBoundedWidth`: bounded-width axioms $(B_k)$,
  varieties $\mathsf{Hb}_k$ and $\mathsf{Br} \cap \mathrm{Mod}(B_k)$, and common-lower-bound
  antichain width bound on $\mathbf{Cm}(\mathbf{A})$.
- `not_free_varBr_equiv_mod_Bk_4`: refutation of the stated `thm:free-Brk` equivalence when
  $H_k$ is replaced by $B_k$, at $W = \mathsf{Br}$ and $n = k = 4$ via a $4$-generated
  $33$-element antichain algebra $\mathbf{Ac}(\mathbf{P}_5)$.
- `hilbertCongr_iInf_le_of_isCompletelyMeetIrred`, `mem_varHbk_iff_cmPosetBoundedWidth`,
  `mem_varBrBk_iff_cmPosetBoundedWidth`: finite meet-primeness of completely meet-irreducible
  congruences in $\mathsf{Hi}$ and the bounded-width characterization theorems.

## Source correspondence & errata

Companion to `free-hilbert-algebras-final.tex`
(`arXiv:2607.18852v1`), Sections 8.1 and 8.2 (`eq:Hk`, `thm:free-Brk`, `eq:Bk`), using the dual
filter separation repair from `MastingAndPure.lean` in place of the multi-element
`thm:PrimeFilter` invocation and recording the `B_k` vs. `H_k` discrepancy in
`not_free_varBr_equiv_mod_Bk_4`.
-/

public section

universe u v w

open CategoryTheory (Bundled)
open FirstOrder (Language)
open FirstOrder.Language
open scoped FirstOrder

namespace Papers.arxiv_2607_18852

open Order (HilbertAlgebra BrouwerianSemilattice HilbertFilter HilbertCongruence)

/-! ### 1. Congruence Correspondence, Distributivity, and Term Realization Helpers -/

section SharedHelpers

private lemma structure_ext {L : Language.{u, v}} {A : Type w} [L.IsAlgebraic]
    {s₁ s₂ : L.Structure A} (h : ∀ {n} (f : L.Functions n) x, s₁.funMap f x = s₂.funMap f x) :
    s₁ = s₂ := by
  cases s₁; cases s₂; congr <;> [funext n f x; funext n r]; exacts [h f x, isEmptyElim r]

private lemma exists_hilbertStr {M : Type w} (s : hilbertLanguage.Structure M)
    (h : @IsHilbertStructure M s) :
    ∃ inst : HilbertAlgebra M, @hilbertStructure M inst = s :=
  ⟨@hilbertAlgebraOfStructure M s h, @hilbertStructure_hilbertAlgebraOfStructure M s h⟩

private lemma oneVal_hi (A : Type w) [HilbertAlgebra A] :
    @oneVal hilbertLanguage hilbertOneTerm A (hilbertStructure A) = ⊤ :=
  let _ := hilbertStructure A; (oneVal_def _ _).trans (realize_hilbertOneTerm _)

private lemma isCompletelyMeetIrred_correspondence_symm {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (c : L.Congruence M) {ν : L.Congruence c.Quotient}
    (hν : IsCompletelyMeetIrred ν) :
    IsCompletelyMeetIrred ((c.correspondence).symm ν).1 := by
  rw [isCompletelyMeetIrred_iff] at hν ⊢
  intro S hS
  have hc_le : c ≤ ((c.correspondence).symm ν).1 := ((c.correspondence).symm ν).2
  have hS_ge : ∀ s ∈ S, c ≤ s := fun s hs ↦ hc_le.trans (hS ▸ sInf_le hs)
  let T : Set (L.Congruence c.Quotient) := {η | ((c.correspondence).symm η).1 ∈ S}
  have hT_eq : sInf T = ν := by
    refine le_antisymm ?_ (le_sInf fun η hη ↦ ?_)
    · have h_le_s : ∀ s ∈ S, ((c.correspondence).symm (sInf T)).1 ≤ s := fun s hs ↦ by
        let η : L.Congruence c.Quotient := c.correspondence ⟨s, hS_ge s hs⟩
        have hη_symm : (c.correspondence).symm η = ⟨s, hS_ge s hs⟩ :=
          (c.correspondence).symm_apply_apply ⟨s, hS_ge s hs⟩
        have hηT : η ∈ T := by
          change ((c.correspondence).symm η).1 ∈ S
          exact (congrArg Subtype.val hη_symm).symm ▸ hs
        have hle' : ((c.correspondence).symm (sInf T)).1 ≤ ((c.correspondence).symm η).1 :=
          Subtype.coe_le_coe.mpr ((c.correspondence).symm.map_rel_iff.mpr (sInf_le hηT))
        exact hle'.trans_eq (congrArg Subtype.val hη_symm)
      have h_le_d : ((c.correspondence).symm (sInf T)).1 ≤ ((c.correspondence).symm ν).1 :=
        hS ▸ le_sInf h_le_s
      exact (c.correspondence).symm.map_rel_iff.mp (Subtype.coe_le_coe.mp h_le_d)
    · have h_le_d : ((c.correspondence).symm ν).1 ≤ ((c.correspondence).symm η).1 :=
        hS ▸ sInf_le hη
      exact (c.correspondence).symm.map_rel_iff.mp (Subtype.coe_le_coe.mp h_le_d)
  exact hν T hT_eq

private lemma isCompletelyMeetIrred_correspondence {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (c : L.Congruence M) {d : L.Congruence M} (hcd : c ≤ d)
    (hd : IsCompletelyMeetIrred d) :
    IsCompletelyMeetIrred (c.correspondence ⟨d, hcd⟩) := by
  have hd_top := hd.ne_top
  rw [isCompletelyMeetIrred_iff] at hd ⊢
  intro S hS
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exfalso
    rw [sInf_empty] at hS
    have htop : d = ⊤ := congrArg Subtype.val <|
      (c.correspondence).injective (hS.symm.trans (c.correspondence_top).symm)
    exact hd_top htop
  · let T : Set (L.Congruence M) := {((c.correspondence).symm η).1 | η ∈ S}
    have hT_eq : sInf T = d := by
      refine le_antisymm ?_ (le_sInf ?_)
      · have hT_ge : ∀ t ∈ T, c ≤ t := by
          rintro t ⟨η, _, rfl⟩; exact ((c.correspondence).symm η).2
        have hc_le : c ≤ sInf T := le_sInf hT_ge
        have h_le : c.correspondence ⟨sInf T, hc_le⟩ ≤ c.correspondence ⟨d, hcd⟩ := by
          rw [← hS]
          refine le_sInf fun η hη ↦ ?_
          have hmem : ((c.correspondence).symm η).1 ∈ T := ⟨η, hη, rfl⟩
          have hsub : (⟨sInf T, hc_le⟩ : {x : L.Congruence M // c ≤ x}) ≤
              (c.correspondence).symm η := Subtype.mk_le_mk.mpr (sInf_le hmem)
          simpa using (c.correspondence).map_rel_iff.mpr hsub
        exact Subtype.mk_le_mk.mp ((c.correspondence).map_rel_iff.mp h_le)
      · rintro t ⟨η, hη, rfl⟩
        have hle : c.correspondence ⟨d, hcd⟩ ≤ η := hS ▸ sInf_le hη
        have hle' := (c.correspondence).symm.map_rel_iff.mpr hle
        rw [(c.correspondence).symm_apply_apply] at hle'
        exact Subtype.mk_le_mk.mp hle'
    obtain ⟨η, hηS, hη_eq⟩ := hd T hT_eq
    have hsub : (c.correspondence).symm η = ⟨d, hcd⟩ := Subtype.ext hη_eq
    have hη_eq' : η = c.correspondence ⟨d, hcd⟩ := by
      rw [← (c.correspondence).apply_symm_apply η, hsub]
    exact hη_eq' ▸ hηS

private def cmPosetLift {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (c : L.Congruence M) : CmPoset L c.Quotient ↪o CmPoset L M where
  toFun ν := ⟨((c.correspondence).symm ν.1).1, isCompletelyMeetIrred_correspondence_symm c ν.2⟩
  inj' ν₁ ν₂ h := by
    have h' : ((c.correspondence).symm ν₁.1).1 = ((c.correspondence).symm ν₂.1).1 :=
      congrArg (fun x : CmPoset L M ↦ x.1) h
    exact Subtype.ext ((c.correspondence).symm.injective (Subtype.ext h'))
  map_rel_iff' {ν₁ ν₂} :=
    Iff.trans Subtype.coe_le_coe.symm (c.correspondence).symm.map_rel_iff

private lemma cmPosetLift_ge {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (c : L.Congruence M) (ν : CmPoset L c.Quotient) : c ≤ (cmPosetLift c ν).1 :=
  ((c.correspondence).symm ν.1).2

private lemma realize_foldrImpTerm {A : Type w} [Top A] [HImp A] [hilbertLanguage.Structure A]
    [CompatibleHilbert A] {α : Type*} (ts : List (hilbertLanguage.Term α))
    (s : hilbertLanguage.Term α) (v : α → A) :
    (foldrImpTerm hilbertImpTerm ts s).realize v =
      (ts.map (·.realize v)).foldr (· ⇨ ·) (s.realize v) := by
  induction ts with
  | nil => rw [foldrImpTerm_nil]; rfl
  | cons t tl ih => rw [foldrImpTerm_cons, realize_hilbertImpTerm, ih]; rfl

private lemma foldr_himp_eq_self_of_forall_eq_top {A : Type*} [HilbertAlgebra A]
    {L : List A} (hL : ∀ x ∈ L, x = ⊤) (s : A) : L.foldr (· ⇨ ·) s = s := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    rw [List.foldr_cons, hL a List.mem_cons_self, HilbertAlgebra.top_himp,
      ih fun b hb ↦ hL b (List.mem_cons_of_mem a hb)]

private lemma foldr_himp_eq_self_of_forall_himp {A : Type*} [HilbertAlgebra A]
    {L : List A} {s : A} (hL : ∀ x ∈ L, x ⇨ s = s) : L.foldr (· ⇨ ·) s = s := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    rw [List.foldr_cons, ih fun b hb ↦ hL b (List.mem_cons_of_mem a hb), hL a List.mem_cons_self]

private lemma hilbertCongr_le_sup_inf (A : Type w) [HilbertAlgebra A] :
    let _ := hilbertStructure A
    ∀ x y z : hilbertLanguage.Congruence A, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ y ⊓ z := fun x y z ↦ by
  let _ := hilbertStructure A
  have hCD := isCongruenceDistributiveClass_varHi ⟨A, hilbertStructure A⟩
    (mem_varHi_iff.mpr (instIsHilbertStructureOfHilbertStructure A))
  exact (isCongruenceDistributive_iff.mp hCD).le_sup_inf x y z

private lemma op_himp_eq_self {D : Type w} [HilbertAlgebra D]
    (hSI : @IsSubdirectlyIrreducible hilbertLanguage D (hilbertStructure D))
    {op : D} (hop : @IsOpremum hilbertLanguage hilbertOneTerm D (hilbertStructure D) op) :
    ∀ {b : D}, b ≠ ⊤ → b ≠ op → op ⇨ b = b := by
  let _ := hilbertStructure D
  have hDHi : Bundled.of (c := hilbertLanguage.Structure) D ∈ varHi.{w} :=
    mem_varHi_iff.mpr (instIsHilbertStructureOfHilbertStructure D)
  obtain ⟨op', μ, _, hop', hμ, hμiff, _⟩ :=
    exists_masting_equiv_of_si_hilbert isEquationalVariety_varHi Set.Subset.rfl hDHi hSI
  obtain rfl : op = op' := IsOpremum.unique (isCongruenceOrderable_varHi _ hDHi) hop hop'
  let μ' : hilbertLanguage.Congruence D := μ
  have hμ' : μ'.IsMonolith := hμ
  change ∀ x : D, μ' (oneVal hilbertOneTerm D) x ↔
    x = oneVal hilbertOneTerm D ∨ x = op at hμiff
  rw [oneVal_hi D] at hμiff
  intro b hb1 hbop
  have hμb : ¬ μ' ⊤ b := by rw [hμiff]; rintro (rfl | rfl) <;> contradiction
  have h := μ'.fun_equiv (f := HilbertOp.imp) (x := ![op, b]) (y := ![⊤, b]) fun i ↦ by
    fin_cases i <;> [exact μ'.symm ((hμiff op).mpr (Or.inr rfl)); exact μ'.refl b]
  change μ' (op ⇨ b) (⊤ ⇨ b) at h; rw [HilbertAlgebra.top_himp] at h
  exact (((isCongruenceOrderable_varHi _ hDHi).monolith_card hμ').2 b (oneVal_hi D ▸ hμb) _
    (μ'.symm h)).symm

private lemma brouwerianHilbertReductStr_eq_hilbertStructure {B : Type w}
    [BrouwerianSemilattice B] :
    @brouwerianHilbertReductStr B (brouwerianStructure B) =
      @hilbertStructure B BrouwerianSemilattice.toHilbertAlgebra :=
  structure_ext fun {n} f _ ↦ match n, f with | 0, .one | 2, .imp => rfl

private lemma realize_hilbertOneTerm_reduct {α : Type*} {B : Type w}
    [brouwerianLanguage.Structure B] (v : α → B) :
    let _ : hilbertLanguage.Structure B := brouwerianHilbertReductStr B
    (hilbertOneTerm : hilbertLanguage.Term α).realize v =
      (brouwerianOneTerm : brouwerianLanguage.Term α).realize v := by
  intro _
  have h1 : (hilbertOneTerm : hilbertLanguage.Term α).realize v =
      Structure.funMap (L := hilbertLanguage) HilbertOp.one default := by
    rw [hilbertOneTerm_def]
    exact Term.realize_constants.trans
      (congrArg (Structure.funMap (L := hilbertLanguage) HilbertOp.one) (Subsingleton.elim _ _))
  have h2 : (brouwerianOneTerm : brouwerianLanguage.Term α).realize v =
      Structure.funMap (L := brouwerianLanguage) BrouwerianOp.one default := by
    rw [brouwerianOneTerm_def]
    exact Term.realize_constants.trans
      (congrArg (Structure.funMap (L := brouwerianLanguage) BrouwerianOp.one)
        (Subsingleton.elim _ _))
  exact h1.trans h2.symm

end SharedHelpers

/-! ### 2. Bounded Height Terms `d_k` and Varieties `varHik` / `varBrHk` -/

section BoundedHeight

/-- Peirce implication term `((b → a) → b) → b`. -/
def peirceTerm {α : Type*} (a b : hilbertLanguage.Term α) : hilbertLanguage.Term α :=
  hilbertImpTerm (hilbertImpTerm (hilbertImpTerm b a) b) b

theorem peirceTerm_def {α : Type*} (a b : hilbertLanguage.Term α) :
    peirceTerm a b = hilbertImpTerm (hilbertImpTerm (hilbertImpTerm b a) b) b := by rfl

@[simp] theorem realize_peirceTerm {α : Type*} {A : Type*} [Top A] [HImp A]
    [hilbertLanguage.Structure A] [CompatibleHilbert A]
    (a b : hilbertLanguage.Term α) (v : α → A) :
    (peirceTerm a b).realize v =
      ((b.realize v ⇨ a.realize v) ⇨ b.realize v) ⇨ b.realize v := by
  simp only [peirceTerm_def, realize_hilbertImpTerm]

/-- Bounded height terms `d_k(x_0, ..., x_{k-1})` in `hilbertLanguage`:
`d_0 = 1`, `d_1 = x_0`, and `d_{k+2} = d_2(d_{k+1}, x_{k+1})`. -/
def boundedHeightTerm : (k : ℕ) → hilbertLanguage.Term (Fin k)
  | 0 => hilbertOneTerm
  | 1 => Term.var 0
  | k + 2 =>
    peirceTerm ((boundedHeightTerm (k + 1)).relabel Fin.castSucc) (Term.var (Fin.last (k + 1)))

theorem boundedHeightTerm_zero : boundedHeightTerm 0 = hilbertOneTerm := by rfl
theorem boundedHeightTerm_one : boundedHeightTerm 1 = Term.var 0 := by rfl
theorem boundedHeightTerm_succ_succ (k : ℕ) :
    boundedHeightTerm (k + 2) =
      peirceTerm ((boundedHeightTerm (k + 1)).relabel Fin.castSucc)
        (Term.var (Fin.last (k + 1))) := by rfl

@[simp] theorem realize_boundedHeightTerm_one {A : Type*} [hilbertLanguage.Structure A]
    (v : Fin 1 → A) : (boundedHeightTerm 1).realize v = v 0 := by
  rw [boundedHeightTerm_one, Term.realize_var]

@[simp] theorem realize_boundedHeightTerm_succ_succ {A : Type*} [Top A] [HImp A]
    [hilbertLanguage.Structure A] [CompatibleHilbert A] (k : ℕ) (v : Fin (k + 2) → A) :
    (boundedHeightTerm (k + 2)).realize v =
      ((v (Fin.last (k + 1)) ⇨ (boundedHeightTerm (k + 1)).realize (v ∘ Fin.castSucc)) ⇨
        v (Fin.last (k + 1))) ⇨ v (Fin.last (k + 1)) := by
  rw [boundedHeightTerm_succ_succ, realize_peirceTerm, Term.realize_relabel, Term.realize_var]

/-- Bounded-height equation `(H_k)` given by `d_{k+1} = 1`. -/
def boundedHeightEq (k : ℕ) : hilbertLanguage.FinEquation :=
  ⟨k + 1, boundedHeightTerm (k + 1), hilbertOneTerm⟩

theorem boundedHeightEq_def (k : ℕ) :
    boundedHeightEq k = ⟨k + 1, boundedHeightTerm (k + 1), hilbertOneTerm⟩ := by rfl

/-- The variety `Hi_k` of Hilbert algebras of height at most `k`, defined by `(H_k)`. -/
def varHik (k : ℕ) : Set (Bundled.{w} hilbertLanguage.Structure) :=
  varHi.{w} ∩ modelsFinEquations.{0, 0, w} {boundedHeightEq k}

theorem varHik_def (k : ℕ) :
    varHik.{w} k = varHi.{w} ∩ modelsFinEquations.{0, 0, w} {boundedHeightEq k} := by rfl

/-- Membership characterization of `varHik k`. -/
theorem mem_varHik_iff {A : Bundled.{w} hilbertLanguage.Structure} {k : ℕ} :
    A ∈ varHik.{w} k ↔
      A ∈ varHi.{w} ∧ SatisfiesEquation A (boundedHeightTerm (k + 1)) hilbertOneTerm := by
  rw [varHik_def, Set.mem_inter_iff, mem_modelsFinEquations_iff]
  simp [boundedHeightEq_def]

/-- Each `varHik k` is an equational variety. -/
theorem isEquationalVariety_varHik (k : ℕ) : IsEquationalVariety (varHik.{w} k) :=
  SubvarietyClass.isEquationalVariety_inter isEquationalVariety_varHi
    (isEquationalVariety_modelsFinEquations {boundedHeightEq k})

/-- `cmPosetHeightLe A k` asserts that every strict chain in `CmPoset hilbertLanguage A` has
cardinality at most `k`. -/
def cmPosetHeightLe (A : Type w) [hilbertLanguage.Structure A] (k : ℕ) : Prop :=
  ∀ (m : ℕ) (f : Fin m → CmPoset hilbertLanguage A), StrictMono f → m ≤ k

theorem cmPosetHeightLe_def (A : Type w) [hilbertLanguage.Structure A] (k : ℕ) :
    cmPosetHeightLe A k =
      ∀ (m : ℕ) (f : Fin m → CmPoset hilbertLanguage A), StrictMono f → m ≤ k := by rfl

/-- Characterization of `cmPosetHeightLe A 0` as `Subsingleton A`. -/
theorem cmPosetHeightLe_zero_iff_subsingleton (A : Type w) [hilbertLanguage.Structure A] :
    cmPosetHeightLe A 0 ↔ Subsingleton A := by
  refine ⟨fun h ↦ ?_, fun h m f _ ↦ ?_⟩
  · rw [← Congruence.bot_eq_top_iff (L := hilbertLanguage)]
    by_contra hne
    obtain ⟨x, y, hxy⟩ : ∃ x y : A, x ≠ y := by
      by_contra hall
      push Not at hall
      exact hne (Congruence.ext fun a b ↦ by simp [hall a b])
    obtain ⟨μ, hμ⟩ := Congruence.exists_maximal_not_rel (L := hilbertLanguage) hxy
    have hle := h 1 (fun _ ↦ ⟨μ, Congruence.isCompletelyMeetIrred_of_maximal_not_rel hμ⟩)
      fun i j hij ↦ absurd hij (by omega)
    omega
  · by_contra hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact (lt_cmCover (f 0)).ne (Subsingleton.elim _ _)

/-- For finite `A`, `cmPosetHeightLe A k` coincides with `Order.posetDepth ≤ k`. -/
theorem cmPosetHeightLe_iff_posetDepth_le (A : Type w) [hilbertLanguage.Structure A]
    [Fintype (CmPoset hilbertLanguage A)] (k : ℕ) :
    cmPosetHeightLe A k ↔ Order.posetDepth (CmPoset hilbertLanguage A) ≤ k := by
  refine ⟨fun h ↦ ?_, fun h m f hf ↦ ?_⟩
  · rw [Order.posetDepth_def]
    exact csSup_le (Order.posetDepth_set_nonempty _) fun m ⟨_, f, hf⟩ ↦ h m f hf
  · rw [Order.posetDepth_def] at h
    exact (le_csSup (Order.posetDepth_set_bddAbove _)
      ⟨StrictMono.card_le_fintype_card hf, f, hf⟩).trans h

private lemma satisfies_boundedHeight_succ_of_si (D : Bundled.{w} hilbertLanguage.Structure)
    (hDHi : D ∈ varHi.{w}) (hDSI : IsSubdirectlyIrreducible hilbertLanguage D) {k : ℕ}
    (ih : ∀ (B : Bundled.{w} hilbertLanguage.Structure), B ∈ varHi.{w} →
      cmPosetHeightLe B k → SatisfiesEquation B (boundedHeightTerm (k + 1)) hilbertOneTerm)
    (hD_height : cmPosetHeightLe D (k + 1)) :
    SatisfiesEquation D (boundedHeightTerm (k + 2)) hilbertOneTerm := by
  rcases D with ⟨D, dstr⟩
  obtain ⟨instD, rfl⟩ := exists_hilbertStr dstr (mem_varHi_iff.mp hDHi)
  let _ := hilbertStructure D
  have hDHi' : Bundled.of (c := hilbertLanguage.Structure) D ∈ varHi.{w} := hDHi
  obtain ⟨op, μ, _, hop, hμ, hμiff, _⟩ :=
    exists_masting_equiv_of_si_hilbert isEquationalVariety_varHi Set.Subset.rfl hDHi' hDSI
  let B : Bundled.{w} hilbertLanguage.Structure :=
    Bundled.of (c := hilbertLanguage.Structure) μ.Quotient
  have hBHi : B ∈ varHi.{w} := isEquationalVariety_varHi.quotient_mem hDHi' μ
  have hB_height : cmPosetHeightLe B k := fun m f hf ↦ by
    have hbot : IsCompletelyMeetIrred (⊥ : hilbertLanguage.Congruence D) :=
      isSubdirectlyIrreducible_iff.mp hDSI
    let g : Fin (m + 1) → CmPoset hilbertLanguage D :=
      Fin.cons ⟨⊥, hbot⟩ fun j ↦ cmPosetLift μ (f j)
    have hg : StrictMono g := by
      intro p q hpq
      cases p using Fin.cases with
      | zero =>
        cases q using Fin.cases with
        | zero => exact absurd hpq (lt_irrefl 0)
        | succ q' =>
          exact Subtype.mk_lt_mk.mpr (lt_of_lt_of_le hμ.bot_lt (cmPosetLift_ge μ (f q')))
      | succ p' =>
        cases q using Fin.cases with
        | zero => exact absurd hpq (Fin.succ_pos p').not_gt
        | succ q' =>
          exact (cmPosetLift μ).lt_iff_lt.mpr (hf (Fin.succ_lt_succ_iff.mp hpq))
    exact Nat.succ_le_succ_iff.mp (hD_height (m + 1) g hg)
  have hBIH := ih B hBHi hB_height
  have hle_op : ∀ x : D, x ≠ (⊤ : D) → x ⇨ op = (⊤ : D) := fun x hx ↦
    (congLe_hilbertAlgebra_iff x op).mp
      (((isOpremum_iff _ _ _).mp hop).2 x (oneVal_hi D ▸ hx))
  rw [satisfiesEquation_iff]
  intro v
  by_contra hne
  rw [realize_boundedHeightTerm_succ_succ, realize_hilbertOneTerm] at hne
  set u : D := (boundedHeightTerm (k + 1)).realize (v ∘ Fin.castSucc)
  set b : D := v (Fin.last (k + 1))
  have hu_ne_top : u ≠ (⊤ : D) := by
    intro hu; rw [hu] at hne
    rw [HilbertAlgebra.himp_top, HilbertAlgebra.top_himp, HilbertAlgebra.himp_self] at hne
    exact hne rfl
  have hu_ne_op : u ≠ op := by
    intro hu; rw [hu] at hne
    by_cases hb : b = (⊤ : D)
    · rw [hb] at hne
      simp only [HilbertAlgebra.himp_top] at hne
      exact hne trivial
    · rw [hle_op b hb, HilbertAlgebra.top_himp, HilbertAlgebra.himp_self] at hne
      exact hne rfl
  have hnot_μ : ¬ μ (⊤ : D) u := by
    change ∀ x : D, μ (oneVal hilbertOneTerm D) x ↔
      x = oneVal hilbertOneTerm D ∨ x = op at hμiff
    rw [← oneVal_hi D, hμiff u, oneVal_hi D]
    rintro (h1 | h2)
    · exact hu_ne_top h1
    · exact hu_ne_op h2
  have htop_realize :
      (hilbertOneTerm : hilbertLanguage.Term (Fin (k + 1))).realize (v ∘ Fin.castSucc) =
        (⊤ : D) :=
    realize_hilbertOneTerm _
  have hq_one := (satisfiesEquation_iff.mp hBIH) (μ.quotMk ∘ v ∘ Fin.castSucc)
  rw [HomClass.realize_term μ.quotMk (t := boundedHeightTerm (k + 1)),
    HomClass.realize_term μ.quotMk (t := hilbertOneTerm),
    htop_realize, Congruence.quotMk_eq_iff] at hq_one
  exact hnot_μ (μ.symm hq_one)

private lemma satisfies_boundedHeight_of_cmPosetHeightLe :
    ∀ k : ℕ, ∀ (A : Bundled.{w} hilbertLanguage.Structure), A ∈ varHi.{w} →
      cmPosetHeightLe A k → SatisfiesEquation A (boundedHeightTerm (k + 1)) hilbertOneTerm := by
  intro k
  induction k with
  | zero =>
    intro A _ hk
    have _ := (cmPosetHeightLe_zero_iff_subsingleton A).mp hk
    rw [satisfiesEquation_iff]
    intro v
    exact Subsingleton.elim _ _
  | succ k ih =>
    intro A hA hk
    let e := birkhoffSubdirectEmbedding hilbertLanguage A
    refine e.satisfiesEquation (SatisfiesEquation.pi fun i ↦ ?_)
    exact satisfies_boundedHeight_succ_of_si
      (Bundled.of (c := hilbertLanguage.Structure) i.1.Quotient)
      (isEquationalVariety_varHi.quotient_mem hA i.1)
      (isSubdirectlyIrreducible_birkhoffQuotient i) ih
      (fun m f hf ↦ hk m (cmPosetLift i.1 ∘ f) fun _ _ hij ↦ (cmPosetLift i.1).lt_iff_lt.mpr
        (hf hij))

private lemma realize_hilbertImpTerm_gen {M : Type w} [hilbertLanguage.Structure M]
    {α : Type*} (t₁ t₂ : hilbertLanguage.Term α) (v : α → M) :
    (hilbertImpTerm t₁ t₂).realize v =
      Structure.funMap (L := hilbertLanguage) HilbertOp.imp ![t₁.realize v, t₂.realize v] := by
  rw [hilbertImpTerm_def]; exact Term.realize_functions_apply₂

private lemma realize_peirceTerm_pair {M : Type w} [hilbertLanguage.Structure M]
    {α : Type*} (a b : hilbertLanguage.Term α) (v : α → M) :
    (peirceTerm a b).realize v =
      (peirceTerm (Term.var 0) (Term.var 1)).realize ![a.realize v, b.realize v] := by
  rw [peirceTerm_def, peirceTerm_def]
  simp only [realize_hilbertImpTerm_gen, Term.realize_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]

private lemma peirce_opremum_eq_opremum (Q : Bundled.{w} hilbertLanguage.Structure)
    (hQHi : Q ∈ varHi.{w}) (hQSI : IsSubdirectlyIrreducible hilbertLanguage Q)
    {op u : Q} (hop : IsOpremum hilbertOneTerm Q op)
    (hu_ne_one : u ≠ oneVal hilbertOneTerm Q) (hu_ne_op : u ≠ op) :
    (peirceTerm (Term.var 0) (Term.var 1)).realize ![u, op] = op := by
  rcases Q with ⟨Q, qstr⟩
  obtain ⟨instQ, rfl⟩ := exists_hilbertStr qstr (mem_varHi_iff.mp hQHi)
  let _ := hilbertStructure Q
  simp only [realize_peirceTerm, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hop_himp_u : op ⇨ u = u :=
    op_himp_eq_self hQSI hop (oneVal_hi Q ▸ hu_ne_one) hu_ne_op
  have hu_himp_op : u ⇨ op = ⊤ :=
    (congLe_hilbertAlgebra_iff u op).mp (((isOpremum_iff _ _ _).mp hop).2 u hu_ne_one)
  rw [hop_himp_u, hu_himp_op, HilbertAlgebra.top_himp]

private lemma cmPosetHeightLe_of_varHik (A : Bundled.{w} hilbertLanguage.Structure) (k : ℕ)
    (hA : A ∈ varHik.{w} k) : cmPosetHeightLe A k := by
  have ⟨hAHi, hAHk⟩ := mem_varHik_iff.mp hA
  intro m f hf
  by_contra hm
  have hkm : k + 1 ≤ m := Nat.lt_of_not_ge hm
  let g : Fin (k + 1) → CmPoset hilbertLanguage A := f ∘ Fin.castLE hkm
  have hg : StrictMono g := fun i j hij ↦ hf (Fin.mk_lt_mk.mpr hij)
  let ν : Fin (k + 1) → CmPoset hilbertLanguage A := fun j ↦ g j.rev
  have hν_anti : ∀ j₁ j₂ : Fin (k + 1), j₁ < j₂ → ν j₂ < ν j₁ := fun j₁ j₂ h12 ↦
    hg (Fin.rev_lt_rev.mpr h12)
  have hex : ∀ j : Fin (k + 1), ∃ a : A, ∃ op : (ν j).1.Quotient,
      IsOpremum hilbertOneTerm (ν j).1.Quotient op ∧ (ν j).1.quotMk a = op := fun j ↦ by
    let Q : Bundled.{w} hilbertLanguage.Structure :=
      Bundled.of (c := hilbertLanguage.Structure) (ν j).1.Quotient
    have hQHi : Q ∈ varHi.{w} := isEquationalVariety_varHi.quotient_mem hAHi (ν j).1
    have hQSI : IsSubdirectlyIrreducible hilbertLanguage Q :=
      Congruence.isSubdirectlyIrreducible_quotient_iff.mpr (ν j).2
    obtain ⟨op, hop⟩ := (lemma_1_fregean_si hilbertOneTerm isFregean_varHi hQHi).mp hQSI
    obtain ⟨a, ha⟩ := (ν j).1.quotMk_surjective op
    exact ⟨a, op, hop, ha⟩
  choose a op hop ha using hex
  have hstep : ∀ j : Fin (k + 1), (ν j).1.quotMk ((boundedHeightTerm (j.1 + 1)).realize
      (fun i : Fin (j.1 + 1) ↦ a (i.castLE (Nat.succ_le_of_lt j.isLt)))) = op j := by
    intro j
    rcases j with ⟨j, hj⟩
    induction j with
    | zero =>
      change (ν ⟨0, hj⟩).1.quotMk ((boundedHeightTerm 1).realize _) = op ⟨0, hj⟩
      rw [realize_boundedHeightTerm_one]
      exact ha ⟨0, hj⟩
    | succ j ih =>
      let j₀ : Fin (k + 1) := ⟨j, Nat.lt_of_succ_lt hj⟩
      let j₁ : Fin (k + 1) := ⟨j + 1, hj⟩
      let Q : Bundled.{w} hilbertLanguage.Structure :=
        Bundled.of (c := hilbertLanguage.Structure) (ν j₁).1.Quotient
      have hQHi : Q ∈ varHi.{w} := isEquationalVariety_varHi.quotient_mem hAHi (ν j₁).1
      have hQSI : IsSubdirectlyIrreducible hilbertLanguage Q :=
        Congruence.isSubdirectlyIrreducible_quotient_iff.mpr (ν j₁).2
      obtain ⟨op', μ₀, _, hop', hμ₀, hμ₀iff, _⟩ :=
        exists_masting_equiv_of_si_hilbert isEquationalVariety_varHi Set.Subset.rfl hQHi hQSI
      have hop_eq : op j₁ = op' :=
        IsOpremum.unique (isCongruenceOrderable_varHi Q hQHi) (hop j₁) hop'
      let mon : hilbertLanguage.Congruence (ν j₁).1.Quotient :=
        (ν j₁).1.correspondence ⟨cmCover (ν j₁).1, (lt_cmCover (ν j₁)).le⟩
      have hmon_eq : mon = μ₀ := (cmCover_isAtom_quotient (ν j₁)).2.unique hμ₀
      have hmon_iff : ∀ x : (ν j₁).1.Quotient,
          mon (oneVal hilbertOneTerm (ν j₁).1.Quotient) x ↔
            x = oneVal hilbertOneTerm (ν j₁).1.Quotient ∨ x = op j₁ := by
        intro x; rw [hmon_eq, hop_eq]; exact hμ₀iff x
      have hcov : cmCover (ν j₁).1 ≤ (ν j₀).1 :=
        cmCover_le_of_lt (hν_anti j₀ j₁ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j)))
      let uA : A := (boundedHeightTerm (j + 1)).realize
        (fun i : Fin (j + 1) ↦ a (i.castLE (Nat.succ_le_of_lt (Nat.lt_of_succ_lt hj))))
      have hop0_ne : op j₀ ≠ oneVal hilbertOneTerm (ν j₀).1.Quotient :=
        ((isOpremum_iff _ _ _).mp (hop j₀)).1
      have hnot_rel_j0 : ¬ (ν j₀).1 (oneVal hilbertOneTerm A) uA := fun hrel ↦
        hop0_ne ((ih (Nat.lt_of_succ_lt hj)).symm.trans
          ((Congruence.quotMk_eq_iff.mpr ((ν j₀).1.symm hrel)).trans
            (HomClass.map_oneVal (ν j₀).1.quotMk hilbertOneTerm)))
      have hnot_mon :
          ¬ mon (oneVal hilbertOneTerm (ν j₁).1.Quotient) ((ν j₁).1.quotMk uA) := by
        intro hm_rel
        dsimp only [mon] at hm_rel
        rw [← HomClass.map_oneVal (ν j₁).1.quotMk hilbertOneTerm,
          Congruence.correspondence_apply, Congruence.quotCongruence_quotMk] at hm_rel
        exact hnot_rel_j0 (hcov hm_rel)
      have hu_ne_one : (ν j₁).1.quotMk uA ≠ oneVal hilbertOneTerm (ν j₁).1.Quotient := fun h ↦
        hnot_mon (h ▸ mon.refl _)
      have hu_ne_op : (ν j₁).1.quotMk uA ≠ op j₁ := fun h ↦
        hnot_mon ((hmon_iff _).mpr (Or.inr h))
      have hv_eq : (fun i : Fin (j + 2) ↦ (ν j₁).1.quotMk (a (i.castLE (Nat.succ_le_of_lt hj)))) ∘
          Fin.castSucc =
          (ν j₁).1.quotMk ∘ fun i : Fin (j + 1) ↦ a (i.castLE (Nat.succ_le_of_lt
            (Nat.lt_of_succ_lt hj))) := rfl
      have hlast : (Fin.last (j + 1)).castLE (Nat.succ_le_of_lt hj) = j₁ := rfl
      rw [← HomClass.realize_term (ν j₁).1.quotMk (t := boundedHeightTerm (j + 2))]
      change (boundedHeightTerm (j + 2)).realize
        (fun i : Fin (j + 2) ↦ (ν j₁).1.quotMk (a (i.castLE (Nat.succ_le_of_lt hj)))) = op j₁
      rw [boundedHeightTerm_succ_succ, realize_peirceTerm_pair, Term.realize_relabel, hv_eq,
        Term.realize_var, hlast, ha j₁,
        HomClass.realize_term (ν j₁).1.quotMk (t := boundedHeightTerm (j + 1))]
      exact peirce_opremum_eq_opremum Q hQHi hQSI (hop j₁) hu_ne_one hu_ne_op
  have hfinal : (ν (Fin.last k)).1.quotMk ((boundedHeightTerm (k + 1)).realize a) =
      op (Fin.last k) := by
    have h := hstep (Fin.last k)
    have hfun : (fun i : Fin (k + 1) ↦ a (i.castLE (Nat.succ_le_of_lt (Fin.last k).isLt))) = a :=
      funext fun i ↦ congrArg a (Fin.ext rfl)
    simpa [Fin.val_last, hfun] using h
  have hsat := congrArg (ν (Fin.last k)).1.quotMk ((satisfiesEquation_iff.mp hAHk) a)
  have h1 : (hilbertOneTerm : hilbertLanguage.Term (Fin (k + 1))).realize a =
      Structure.funMap (L := hilbertLanguage) HilbertOp.one default := by
    rw [hilbertOneTerm_def]
    exact Term.realize_constants.trans
      (congrArg (Structure.funMap (L := hilbertLanguage) HilbertOp.one) (Subsingleton.elim _ _))
  have h2 : oneVal hilbertOneTerm A =
      Structure.funMap (L := hilbertLanguage) HilbertOp.one default := by
    rw [oneVal_def, hilbertOneTerm_def]
    exact Term.realize_constants.trans
      (congrArg (Structure.funMap (L := hilbertLanguage) HilbertOp.one) (Subsingleton.elim _ _))
  rw [h1.trans h2.symm, HomClass.map_oneVal] at hsat
  rw [hsat] at hfinal
  exact ((isOpremum_iff _ _ _).mp (hop (Fin.last k))).1 hfinal.symm

/-- **Bounded Height Characterization (`varHik`)**: for `A ∈ varHi`, `A ∈ varHik k` iff every
strict chain in `CmPoset hilbertLanguage A` has cardinality at most `k`. -/
theorem mem_varHik_iff_cmPosetHeightLe {A : Bundled.{w} hilbertLanguage.Structure}
    (hA : A ∈ varHi.{w}) (k : ℕ) : A ∈ varHik.{w} k ↔ cmPosetHeightLe A k :=
  ⟨cmPosetHeightLe_of_varHik A k,
    fun hk ↦ mem_varHik_iff.mpr ⟨hA, satisfies_boundedHeight_of_cmPosetHeightLe k A hA hk⟩⟩

/-- Bounded-height terms translated to `brouwerianLanguage`. -/
def boundedHeightTermBr (k : ℕ) : brouwerianLanguage.Term (Fin k) :=
  reductHilbertTerm (boundedHeightTerm k)

theorem boundedHeightTermBr_def (k : ℕ) :
    boundedHeightTermBr k = reductHilbertTerm (boundedHeightTerm k) := by rfl

/-- Bounded-height equation `(H_k)` in `brouwerianLanguage`. -/
def boundedHeightEqBr (k : ℕ) : brouwerianLanguage.FinEquation :=
  ⟨k + 1, boundedHeightTermBr (k + 1), brouwerianOneTerm⟩

theorem boundedHeightEqBr_def (k : ℕ) :
    boundedHeightEqBr k = ⟨k + 1, boundedHeightTermBr (k + 1), brouwerianOneTerm⟩ := by rfl

/-- The variety `Br_k` of Brouwerian semilattices of height at most `k`, defined by `(H_k)`. -/
def varBrHk (k : ℕ) : Set (Bundled.{w} brouwerianLanguage.Structure) :=
  varBr.{w} ∩ modelsFinEquations.{0, 0, w} {boundedHeightEqBr k}

theorem varBrHk_def (k : ℕ) :
    varBrHk.{w} k = varBr.{w} ∩ modelsFinEquations.{0, 0, w} {boundedHeightEqBr k} := by rfl

/-- Membership characterization of `varBrHk k`. -/
theorem mem_varBrHk_iff {B : Bundled.{w} brouwerianLanguage.Structure} {k : ℕ} :
    B ∈ varBrHk.{w} k ↔
      B ∈ varBr.{w} ∧ SatisfiesEquation B (boundedHeightTermBr (k + 1)) brouwerianOneTerm := by
  rw [varBrHk_def, Set.mem_inter_iff, mem_modelsFinEquations_iff]
  simp [boundedHeightEqBr_def]

/-- Each `varBrHk k` is an equational variety. -/
theorem isEquationalVariety_varBrHk (k : ℕ) : IsEquationalVariety (varBrHk.{w} k) :=
  SubvarietyClass.isEquationalVariety_inter isEquationalVariety_varBr
    (isEquationalVariety_modelsFinEquations {boundedHeightEqBr k})

private lemma cmPosetHeightLe_brouwerian_aux {B : Type w} [BrouwerianSemilattice B] (k : ℕ) :
    let _ := @hilbertStructure B BrouwerianSemilattice.toHilbertAlgebra
    let _ := brouwerianStructure B
    cmPosetHeightLe B k ↔
      ∀ (m : ℕ) (f : Fin m → CmPoset brouwerianLanguage B), StrictMono f → m ≤ k := by
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  let e := cmPosetReductOrderIso B
  exact ⟨fun h m f hf ↦ h m (e ∘ f) (e.strictMono.comp hf),
    fun h m f hf ↦ h m (e.symm ∘ f) (e.symm.strictMono.comp hf)⟩

/-- For `B ∈ varBr`, `cmPosetHeightLe (brouwerianToHilbert B) k` agrees with the chain-length
bound in `CmPoset brouwerianLanguage B`. -/
theorem cmPosetHeightLe_brouwerianToHilbert_iff {B : Bundled.{w} brouwerianLanguage.Structure}
    (hB : B ∈ varBr.{w}) (k : ℕ) :
    cmPosetHeightLe (brouwerianToHilbert B) k ↔
      ∀ (m : ℕ) (f : Fin m → CmPoset brouwerianLanguage B), StrictMono f → m ≤ k := by
  rcases B with ⟨B, bstr⟩
  let instB : BrouwerianSemilattice B :=
    @brouwerianSemilatticeOfStructure B bstr (mem_varBr_iff.mp hB)
  have hBstr : @brouwerianStructure B instB = bstr :=
    @brouwerianStructure_brouwerianSemilatticeOfStructure B bstr (mem_varBr_iff.mp hB)
  have h_aux := @cmPosetHeightLe_brouwerian_aux B instB k
  change @cmPosetHeightLe B (@brouwerianHilbertReductStr B bstr) k ↔
    ∀ (m : ℕ) (f : Fin m → @CmPoset brouwerianLanguage B bstr), StrictMono f → m ≤ k
  rw [← hBstr, brouwerianHilbertReductStr_eq_hilbertStructure]
  exact h_aux

/-- **Bounded Height Characterization (`varBrHk`)**: for `B ∈ varBr`, `B ∈ varBrHk k` iff
`cmPosetHeightLe (brouwerianToHilbert B) k`. -/
theorem mem_varBrHk_iff_cmPosetHeightLe {B : Bundled.{w} brouwerianLanguage.Structure}
    (hB : B ∈ varBr.{w}) (k : ℕ) :
    B ∈ varBrHk.{w} k ↔ cmPosetHeightLe (brouwerianToHilbert B) k := by
  have hsat : SatisfiesEquation B (boundedHeightTermBr (k + 1)) brouwerianOneTerm ↔
      SatisfiesEquation (brouwerianToHilbert B) (boundedHeightTerm (k + 1)) hilbertOneTerm := by
    refine forall_congr' fun v ↦ ?_
    rw [boundedHeightTermBr_def, ← realize_reductHilbertTerm, ← realize_hilbertOneTerm_reduct]
    rfl
  rw [mem_varBrHk_iff, and_iff_right hB, hsat,
    ← mem_varHik_iff_cmPosetHeightLe (mem_varHi_brouwerianToHilbert hB) k, mem_varHik_iff]
  exact (and_iff_right (mem_varHi_brouwerianToHilbert hB)).symm

end BoundedHeight

/-! ### 3. Bounded Width Terms `(B_k)` and Refutation of `thm:free-Brk` -/

section BoundedWidthDefsAndDisproof

/-- Auxiliary term `q_{k, i}(x_0, ..., x_k) = {x_j : j ≠ i} → x_i` over `Fin (k + 2)`. -/
def boundedWidthQTerm (k : ℕ) (i : Fin (k + 1)) : hilbertLanguage.Term (Fin (k + 2)) :=
  foldrImpTerm hilbertImpTerm
    (((List.finRange (k + 1)).filter (· != i)).map (fun j ↦ Term.var j.castSucc))
    (Term.var i.castSucc)

theorem boundedWidthQTerm_def (k : ℕ) (i : Fin (k + 1)) :
    boundedWidthQTerm k i = foldrImpTerm hilbertImpTerm
      (((List.finRange (k + 1)).filter (· != i)).map (fun j ↦ Term.var j.castSucc))
      (Term.var i.castSucc) := by rfl

/-- Bounded-width left-hand term `{q_{k, i}(x) → y | i : Fin (k + 1)} → y` of `(B_k)`. -/
def boundedWidthTerm (k : ℕ) : hilbertLanguage.Term (Fin (k + 2)) :=
  foldrImpTerm hilbertImpTerm
    ((List.finRange (k + 1)).map fun i ↦
      hilbertImpTerm (boundedWidthQTerm k i) (Term.var (Fin.last (k + 1))))
    (Term.var (Fin.last (k + 1)))

theorem boundedWidthTerm_def (k : ℕ) :
    boundedWidthTerm k = foldrImpTerm hilbertImpTerm
      ((List.finRange (k + 1)).map fun i ↦
        hilbertImpTerm (boundedWidthQTerm k i) (Term.var (Fin.last (k + 1))))
      (Term.var (Fin.last (k + 1))) := by rfl

/-- Bounded-width term `(B_k)` translated to `brouwerianLanguage`. -/
def boundedWidthTermBr (k : ℕ) : brouwerianLanguage.Term (Fin (k + 2)) :=
  reductHilbertTerm (boundedWidthTerm k)

theorem boundedWidthTermBr_def (k : ℕ) :
    boundedWidthTermBr k = reductHilbertTerm (boundedWidthTerm k) := by rfl

private lemma realize_boundedWidthQTerm {A : Type w} [Top A] [HImp A]
    [hilbertLanguage.Structure A] [CompatibleHilbert A] (k : ℕ) (i : Fin (k + 1))
    (v : Fin (k + 2) → A) :
    (boundedWidthQTerm k i).realize v =
      (((List.finRange (k + 1)).filter (· != i)).map (fun j ↦ v j.castSucc)).foldr
        (· ⇨ ·) (v i.castSucc) := by
  rw [boundedWidthQTerm_def, realize_foldrImpTerm, List.map_map]
  rfl

private lemma realize_boundedWidthTerm {A : Type w} [Top A] [HImp A] [hilbertLanguage.Structure A]
    [CompatibleHilbert A] (k : ℕ) (v : Fin (k + 2) → A) :
    (boundedWidthTerm k).realize v =
      ((List.finRange (k + 1)).map (fun i ↦
        (boundedWidthQTerm k i).realize v ⇨ v (Fin.last (k + 1)))).foldr
        (· ⇨ ·) (v (Fin.last (k + 1))) := by
  rw [boundedWidthTerm_def, realize_foldrImpTerm, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, realize_hilbertImpTerm, Term.realize_var]

private inductive FiveStarPoset : Type
  | bot : FiveStarPoset
  | leaf : Fin 5 → FiveStarPoset
  deriving DecidableEq

private instance : Finite FiveStarPoset :=
  Finite.of_equiv (Option (Fin 5))
    ⟨fun | none => .bot | some i => .leaf i, fun | .bot => none | .leaf i => some i,
      fun | none => rfl | some _ => rfl, fun | .bot => rfl | .leaf _ => rfl⟩

private instance : PartialOrder FiveStarPoset where
  le x y := x = .bot ∨ x = y
  le_refl _ := Or.inr rfl
  le_trans x y z h1 h2 := by rcases h1 with rfl | rfl; exacts [Or.inl rfl, h2]
  le_antisymm x y h1 h2 := by
    rcases h1 with rfl | rfl
    · rcases h2 with rfl | h2; exacts [rfl, h2.symm]
    · rfl

private lemma fiveStar_bot_le (x : FiveStarPoset) : FiveStarPoset.bot ≤ x := Or.inl rfl

private lemma fiveStar_leaf_le_iff {i j : Fin 5} :
    FiveStarPoset.leaf i ≤ FiveStarPoset.leaf j ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  rcases h with h1 | h2
  · cases h1
  · exact FiveStarPoset.leaf.inj h2

private lemma ulift_fiveStar_singleton_himp_leaf {P : Type w} [PartialOrder P]
    (toFive : P ≃o FiveStarPoset) (i j : Fin 5) (hij : i ≠ j) :
    AcAlg.singleton (toFive.symm (.leaf j)) ⇨ AcAlg.singleton (toFive.symm (.leaf i)) =
      AcAlg.singleton (toFive.symm (.leaf i)) := by
  classical
  rw [AcAlg.himp_singleton_singleton, ite_eq_right_iff]
  intro hle
  have h' : FiveStarPoset.leaf i ≤ FiveStarPoset.leaf j := by
    simpa using toFive.le_iff_le.mpr hle
  exact absurd (fiveStar_leaf_le_iff.mp h') hij

private def fiveStarLeafSet {P : Type w} [PartialOrder P] (toFive : P ≃o FiveStarPoset)
    (S : Finset (Fin 5)) : AcAlg P :=
  ⟨⟨{x | ∃ i ∈ S, toFive x = .leaf i}, by
    rintro _ ⟨i, _, hi⟩ _ ⟨j, _, hj⟩ hne hle
    have hij : FiveStarPoset.leaf i ≤ FiveStarPoset.leaf j :=
      hi ▸ hj ▸ toFive.le_iff_le.mpr hle
    exact hne (toFive.injective (hi.trans ((congrArg FiveStarPoset.leaf
      (fiveStar_leaf_le_iff.mp hij)).trans hj.symm)))⟩⟩

private lemma mem_fiveStarLeafSet {P : Type w} [PartialOrder P] (toFive : P ≃o FiveStarPoset)
    (S : Finset (Fin 5)) (x : P) :
    x ∈ fiveStarLeafSet toFive S ↔ ∃ i ∈ S, toFive x = .leaf i := Iff.rfl

private lemma fiveStarLeafSet_singleton {P : Type w} [PartialOrder P]
    (toFive : P ≃o FiveStarPoset) (i : Fin 5) :
    fiveStarLeafSet toFive {i} = AcAlg.singleton (toFive.symm (.leaf i)) := by
  apply SetLike.ext; intro x
  simp only [mem_fiveStarLeafSet, AcAlg.mem_singleton_iff, Finset.mem_singleton, exists_eq_left]
  exact ⟨fun h ↦ toFive.injective (h.trans (toFive.apply_symm_apply _).symm),
    fun h ↦ h ▸ toFive.apply_symm_apply _⟩

private lemma fiveStarLeafSet_himp {P : Type w} [PartialOrder P] (toFive : P ≃o FiveStarPoset)
    (S₁ S₂ : Finset (Fin 5)) :
    fiveStarLeafSet toFive S₁ ⇨ fiveStarLeafSet toFive S₂ =
      fiveStarLeafSet toFive (S₂ \ S₁) := by
  apply SetLike.ext; intro x
  simp only [AcAlg.mem_himp_iff, mem_fiveStarLeafSet, Finset.mem_sdiff]
  refine ⟨fun ⟨⟨i, hi₂, hx⟩, hc⟩ ↦ ⟨i, ⟨hi₂, fun hi₁ ↦ ?_⟩, hx⟩,
    fun ⟨i, ⟨hi₂, hi₁⟩, hx⟩ ↦ ⟨⟨i, hi₂, hx⟩, fun c ⟨j, hj₁, hc⟩ hle ↦ ?_⟩⟩
  · have hle : toFive x ≤ toFive (toFive.symm (.leaf i)) := by rw [hx, toFive.apply_symm_apply]
    exact hc (toFive.symm (.leaf i)) ⟨i, hi₁, toFive.apply_symm_apply _⟩
      (toFive.le_iff_le.mp hle)
  · have h' : FiveStarPoset.leaf i ≤ FiveStarPoset.leaf j :=
      hx ▸ hc ▸ toFive.le_iff_le.mpr hle
    exact hi₁ ((fiveStar_leaf_le_iff.mp h') ▸ hj₁)

private lemma ulift_fiveStar_closure_eq_top :
    let _ : PartialOrder (ULift.{w} FiveStarPoset) :=
      PartialOrder.lift ULift.down ULift.down_injective
    let _ := acBrouwerianStr (ULift.{w} FiveStarPoset)
    ∃ g : Fin 4 → AcAlg (ULift.{w} FiveStarPoset),
      Substructure.closure brouwerianLanguage (Set.range g) = ⊤ := by
  let _ : PartialOrder (ULift.{w} FiveStarPoset) :=
    PartialOrder.lift ULift.down ULift.down_injective
  let toFive : ULift.{w} FiveStarPoset ≃o FiveStarPoset := ⟨Equiv.ulift, Iff.rfl⟩
  let _ := acBrouwerianStr (ULift.{w} FiveStarPoset)
  let g₀ := fiveStarLeafSet toFive {0, 2, 4}
  let g₁ := fiveStarLeafSet toFive {1, 2}
  let g₂ := fiveStarLeafSet toFive {3, 4}
  let g₃ := AcAlg.singleton (toFive.symm .bot)
  let g : Fin 4 → AcAlg (ULift.{w} FiveStarPoset) := ![g₀, g₁, g₂, g₃]
  refine ⟨g, eq_top_iff.mpr fun C _ ↦ ?_⟩
  let S := Substructure.closure brouwerianLanguage (Set.range g)
  have hg₀ : g₀ ∈ S := Substructure.subset_closure ⟨0, rfl⟩
  have hg₁ : g₁ ∈ S := Substructure.subset_closure ⟨1, rfl⟩
  have hg₂ : g₂ ∈ S := Substructure.subset_closure ⟨2, rfl⟩
  have hg₃ : g₃ ∈ S := Substructure.subset_closure ⟨3, rfl⟩
  have htopS : (⊤ : AcAlg (ULift.{w} FiveStarPoset)) ∈ S := by
    simpa [CompatibleBrouwerian.funMap_one] using
      S.fun_mem (BrouwerianOp.one : brouwerianLanguage.Functions 0) Fin.elim0 fun i ↦ Fin.elim0 i
  have hinfS {x y : AcAlg (ULift.{w} FiveStarPoset)} (hx : x ∈ S) (hy : y ∈ S) : x ⊓ y ∈ S := by
    simpa [CompatibleBrouwerian.funMap_inf] using
      S.fun_mem (BrouwerianOp.inf : brouwerianLanguage.Functions 2) ![x, y] fun i ↦ by
        fin_cases i <;> assumption
  have himpS {x y : AcAlg (ULift.{w} FiveStarPoset)} (hx : x ∈ S) (hy : y ∈ S) : x ⇨ y ∈ S := by
    simpa [CompatibleBrouwerian.funMap_imp] using
      S.fun_mem (BrouwerianOp.imp : brouwerianLanguage.Functions 2) ![x, y] fun i ↦ by
        fin_cases i <;> assumption
  have hs1 : AcAlg.singleton (toFive.symm (.leaf 1)) ∈ S := by
    have heq : g₀ ⇨ g₁ = AcAlg.singleton (toFive.symm (.leaf 1)) := by
      dsimp only [g₀, g₁]
      rw [fiveStarLeafSet_himp, show ({1, 2} : Finset (Fin 5)) \ {0, 2, 4} = {1} by decide,
        fiveStarLeafSet_singleton]
    exact heq ▸ himpS hg₀ hg₁
  have hs2 : AcAlg.singleton (toFive.symm (.leaf 2)) ∈ S := by
    have heq : AcAlg.singleton (toFive.symm (.leaf 1)) ⇨ g₁ =
        AcAlg.singleton (toFive.symm (.leaf 2)) := by
      dsimp only [g₁]
      rw [← fiveStarLeafSet_singleton, fiveStarLeafSet_himp,
        show ({1, 2} : Finset (Fin 5)) \ {1} = {2} by decide, fiveStarLeafSet_singleton]
    exact heq ▸ himpS hs1 hg₁
  have hs3 : AcAlg.singleton (toFive.symm (.leaf 3)) ∈ S := by
    have heq : g₀ ⇨ g₂ = AcAlg.singleton (toFive.symm (.leaf 3)) := by
      dsimp only [g₀, g₂]
      rw [fiveStarLeafSet_himp, show ({3, 4} : Finset (Fin 5)) \ {0, 2, 4} = {3} by decide,
        fiveStarLeafSet_singleton]
    exact heq ▸ himpS hg₀ hg₂
  have hs4 : AcAlg.singleton (toFive.symm (.leaf 4)) ∈ S := by
    have heq : AcAlg.singleton (toFive.symm (.leaf 3)) ⇨ g₂ =
        AcAlg.singleton (toFive.symm (.leaf 4)) := by
      dsimp only [g₂]
      rw [← fiveStarLeafSet_singleton, fiveStarLeafSet_himp,
        show ({3, 4} : Finset (Fin 5)) \ {3} = {4} by decide, fiveStarLeafSet_singleton]
    exact heq ▸ himpS hs3 hg₂
  have hs0 : AcAlg.singleton (toFive.symm (.leaf 0)) ∈ S := by
    have heq : g₂ ⇨ (g₁ ⇨ g₀) = AcAlg.singleton (toFive.symm (.leaf 0)) := by
      dsimp only [g₀, g₁, g₂]
      rw [fiveStarLeafSet_himp, fiveStarLeafSet_himp,
        show (({0, 2, 4} : Finset (Fin 5)) \ {1, 2}) \ {3, 4} = {0} by decide,
        fiveStarLeafSet_singleton]
    exact heq ▸ himpS hg₂ (himpS hg₁ hg₀)
  have hs_all : ∀ p : ULift.{w} FiveStarPoset, AcAlg.singleton p ∈ S := by
    rintro ⟨_ | i⟩
    · exact hg₃
    · fin_cases i <;> assumption
  have hfin : Finite (ULift.{w} FiveStarPoset) :=
    Finite.of_equiv FiveStarPoset Equiv.ulift.symm
  rw [← AcAlg.eq_finset_inf_singleton C]
  induction (C : Set (ULift.{w} FiveStarPoset)).toFinite.toFinset using Finset.induction_on with
  | empty => exact htopS
  | @insert p F _ ih => rw [Finset.inf_insert]; exact hinfS (hs_all p) ih

/-- **Refutation of the `B_k`-variant of `thm:free-Brk`**: replacing `H_k` by the bounded-width
axiom `B_k` makes `FreeAlgebra varBr (ULift (Fin 4))` fail to be isomorphic to
`FreeAlgebra (varBr ∩ Mod(B_4)) (ULift (Fin 4))`, witnessed by the `4`-generated `33`-element
antichain algebra `AcAlg (ULift FiveStarPoset)`. -/
theorem not_free_varBr_equiv_mod_Bk_4 :
    ¬ Nonempty (FreeAlgebra varBr.{w} (ULift.{v} (Fin 4)) ≃[brouwerianLanguage]
      FreeAlgebra (varBr.{w} ∩ modelsFinEquations.{0, 0, w}
        {⟨6, boundedWidthTermBr 4, brouwerianOneTerm⟩}) (ULift.{v} (Fin 4))) := by
  rintro ⟨e⟩
  let P := ULift.{w} FiveStarPoset
  let instP : PartialOrder P := PartialOrder.lift ULift.down ULift.down_injective
  let toFive : P ≃o FiveStarPoset := ⟨Equiv.ulift, Iff.rfl⟩
  let _ := acBrouwerianStr P
  let _ := brouwerianHilbertReductStr (AcAlg P)
  let _ : HilbertAlgebra (AcAlg P) := Order.BrouwerianSemilattice.toHilbertAlgebra
  have hB₅ : Bundled.of (c := brouwerianLanguage.Structure) (AcAlg P) ∈ varBr.{w} :=
    acBrouwerianBundled_mem_varBr P
  obtain ⟨g, hg⟩ := ulift_fiveStar_closure_eq_top.{w}
  let φ : FreeAlgebra varBr.{w} (ULift.{v} (Fin 4)) →[brouwerianLanguage] AcAlg P :=
    FreeAlgebra.liftOfMem hB₅ (fun u ↦ g u.down)
  have hφ_surj : Function.Surjective φ := fun x ↦ by
    have hrange : (Substructure.closure brouwerianLanguage (Set.range g) : Set (AcAlg P)) ≤
        (φ.range : Set (AcAlg P)) := Substructure.closure_le.mpr <| by
      rintro _ ⟨i, rfl⟩
      exact ⟨FreeAlgebra.iot varBr.{w} _ (ULift.up i), FreeAlgebra.liftOfMem_iot hB₅ _ _⟩
    rw [hg, Substructure.coe_top] at hrange
    exact hrange trivial
  let K₂ := varBr.{w} ∩ modelsFinEquations.{0, 0, w}
    {⟨6, boundedWidthTermBr 4, brouwerianOneTerm⟩}
  have hK₂_eq : equationalCongruence K₂ (Fin 6) (boundedWidthTermBr 4) brouwerianOneTerm := by
    rw [equationalCongruence_rel]
    intro M hM
    exact (mem_modelsFinEquations_iff.mp hM.2) ⟨6, boundedWidthTermBr 4, brouwerianOneTerm⟩ rfl
  have hFree₂ : SatisfiesEquation (FreeAlgebra K₂ (ULift.{v} (Fin 4)))
      (boundedWidthTermBr 4) brouwerianOneTerm :=
    FreeAlgebra.satisfiesEquation_of_equationalCongruence (ULift.{v} (Fin 4)) hK₂_eq
  have hFree₁ : SatisfiesEquation (FreeAlgebra varBr.{w} (ULift.{v} (Fin 4)))
      (boundedWidthTermBr 4) brouwerianOneTerm :=
    (e.satisfiesEquation_iff).mpr hFree₂
  have hB₅_sat : SatisfiesEquation (AcAlg P) (boundedWidthTermBr 4) brouwerianOneTerm :=
    SatisfiesEquation.of_surjective φ hφ_surj hFree₁
  let val : Fin 6 → AcAlg P := fun i ↦
    if h : i.1 < 5 then AcAlg.singleton (toFive.symm (.leaf ⟨i.1, h⟩))
    else AcAlg.singleton (toFive.symm .bot)
  have hval_cast (i : Fin 5) : val i.castSucc = AcAlg.singleton (toFive.symm (.leaf i)) := by
    simp [val, i.isLt]
  have hval_last : val (Fin.last 5) = AcAlg.singleton (toFive.symm .bot) := by
    simp [val]
  have hq : ∀ i : Fin 5, (boundedWidthQTerm 4 i).realize val =
      AcAlg.singleton (toFive.symm (.leaf i)) := fun i ↦ by
    rw [realize_boundedWidthQTerm, hval_cast i]
    refine foldr_himp_eq_self_of_forall_himp ?_
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have hij : i ≠ j := by
      simp only [List.mem_filter, List.mem_finRange, bne_iff_ne, true_and] at hj
      exact hj.symm
    rw [hval_cast j]
    exact ulift_fiveStar_singleton_himp_leaf toFive i j hij
  have hsat_val := (satisfiesEquation_iff.mp hB₅_sat) val
  rw [boundedWidthTermBr_def, ← realize_reductHilbertTerm,
    ← realize_hilbertOneTerm_reduct] at hsat_val
  change (boundedWidthTerm 4).realize val =
    (hilbertOneTerm : hilbertLanguage.Term (Fin 6)).realize val at hsat_val
  rw [realize_boundedWidthTerm, realize_hilbertOneTerm] at hsat_val
  have hfold : ((List.finRange 5).map (fun i ↦
      (boundedWidthQTerm 4 i).realize val ⇨ val (Fin.last 5))).foldr (· ⇨ ·) (val (Fin.last 5)) =
      val (Fin.last 5) := by
    refine foldr_himp_eq_self_of_forall_eq_top (fun z hz ↦ ?_) _
    rw [List.mem_map] at hz
    obtain ⟨i, _, rfl⟩ := hz
    classical
    rw [hq i, hval_last, AcAlg.himp_singleton_singleton, ite_eq_left_iff]
    intro hnot
    exfalso; apply hnot
    exact toFive.le_iff_le.mp (fiveStar_bot_le _)
  rw [hfold, hval_last] at hsat_val
  have hmem : toFive.symm .bot ∈ ((⊤ : AcAlg P) : Set P) := by
    rw [← hsat_val]; exact AcAlg.mem_singleton_iff.mpr rfl
  rw [AcAlg.coe_top] at hmem
  exact hmem

end BoundedWidthDefsAndDisproof

/-! ### 4. Bounded Width Varieties `varHbk` / `varBrBk` and Characterization Theorem -/

section BoundedWidthCharacterization

/-- Bounded-width equation `(B_k)` in `hilbertLanguage`. -/
def boundedWidthEq (k : ℕ) : hilbertLanguage.FinEquation :=
  ⟨k + 2, boundedWidthTerm k, hilbertOneTerm⟩

theorem boundedWidthEq_def (k : ℕ) :
    boundedWidthEq k = ⟨k + 2, boundedWidthTerm k, hilbertOneTerm⟩ := by rfl

/-- Bounded-width equation `(B_k)` in `brouwerianLanguage`. -/
def boundedWidthEqBr (k : ℕ) : brouwerianLanguage.FinEquation :=
  ⟨k + 2, boundedWidthTermBr k, brouwerianOneTerm⟩

theorem boundedWidthEqBr_def (k : ℕ) :
    boundedWidthEqBr k = ⟨k + 2, boundedWidthTermBr k, brouwerianOneTerm⟩ := by rfl

/-- The variety `Hb_k` of Hilbert algebras of bounded width `k`, defined by `(B_k)`. -/
def varHbk (k : ℕ) : Set (Bundled.{w} hilbertLanguage.Structure) :=
  varHi.{w} ∩ modelsFinEquations.{0, 0, w} {boundedWidthEq k}

theorem varHbk_def (k : ℕ) :
    varHbk.{w} k = varHi.{w} ∩ modelsFinEquations.{0, 0, w} {boundedWidthEq k} := by rfl

/-- Membership characterization of `varHbk k`. -/
theorem mem_varHbk_iff {A : Bundled.{w} hilbertLanguage.Structure} {k : ℕ} :
    A ∈ varHbk.{w} k ↔
      A ∈ varHi.{w} ∧ SatisfiesEquation A (boundedWidthTerm k) hilbertOneTerm := by
  rw [varHbk_def, Set.mem_inter_iff, mem_modelsFinEquations_iff]
  simp [boundedWidthEq_def]

/-- Each `varHbk k` is an equational variety. -/
theorem isEquationalVariety_varHbk (k : ℕ) : IsEquationalVariety (varHbk.{w} k) :=
  SubvarietyClass.isEquationalVariety_inter isEquationalVariety_varHi
    (isEquationalVariety_modelsFinEquations {boundedWidthEq k})

/-- The variety `Br ∩ Mod(B_k)` of Brouwerian semilattices of bounded width `k`. -/
def varBrBk (k : ℕ) : Set (Bundled.{w} brouwerianLanguage.Structure) :=
  varBr.{w} ∩ modelsFinEquations.{0, 0, w} {boundedWidthEqBr k}

theorem varBrBk_def (k : ℕ) :
    varBrBk.{w} k = varBr.{w} ∩ modelsFinEquations.{0, 0, w} {boundedWidthEqBr k} := by rfl

/-- Membership characterization of `varBrBk k`. -/
theorem mem_varBrBk_iff {B : Bundled.{w} brouwerianLanguage.Structure} {k : ℕ} :
    B ∈ varBrBk.{w} k ↔
      B ∈ varBr.{w} ∧ SatisfiesEquation B (boundedWidthTermBr k) brouwerianOneTerm := by
  rw [varBrBk_def, Set.mem_inter_iff, mem_modelsFinEquations_iff]
  simp [boundedWidthEqBr_def]

/-- Each `varBrBk k` is an equational variety. -/
theorem isEquationalVariety_varBrBk (k : ℕ) : IsEquationalVariety (varBrBk.{w} k) :=
  SubvarietyClass.isEquationalVariety_inter isEquationalVariety_varBr
    (isEquationalVariety_modelsFinEquations {boundedWidthEqBr k})

/-- `cmPosetBoundedWidth A k` asserts that every antichain in `CmPoset hilbertLanguage A`
possessing a common lower bound in `CmPoset hilbertLanguage A` has size at most `k`. -/
def cmPosetBoundedWidth (A : Type w) [hilbertLanguage.Structure A] (k : ℕ) : Prop :=
  ∀ (m : ℕ) (f : Fin m → CmPoset hilbertLanguage A) (lb : CmPoset hilbertLanguage A),
    (∀ i, lb ≤ f i) → (Pairwise fun i j ↦ ¬ (f i ≤ f j)) → m ≤ k

theorem cmPosetBoundedWidth_def (A : Type w) [hilbertLanguage.Structure A] (k : ℕ) :
    cmPosetBoundedWidth A k =
      ∀ (m : ℕ) (f : Fin m → CmPoset hilbertLanguage A) (lb : CmPoset hilbertLanguage A),
        (∀ i, lb ≤ f i) → (Pairwise fun i j ↦ ¬ (f i ≤ f j)) → m ≤ k := by rfl

/-- Finite meet-primeness of completely meet-irreducible congruences in `varHi`:
for `A ∈ varHi`, `(⨅ i : Fin m, c i) ≤ μ.1 → ∃ i, c i ≤ μ.1`. -/
theorem hilbertCongr_iInf_le_of_isCompletelyMeetIrred
    {A : Bundled.{w} hilbertLanguage.Structure} (hA : A ∈ varHi.{w})
    (μ : CmPoset hilbertLanguage A) {m : ℕ} (c : Fin m → hilbertLanguage.Congruence A)
    (hle : (⨅ i, c i) ≤ μ.1) : ∃ i : Fin m, c i ≤ μ.1 := by
  rcases A with ⟨A, astr⟩
  obtain ⟨instA, rfl⟩ := exists_hilbertStr astr (mem_varHi_iff.mp hA)
  let _ := hilbertStructure A
  let _ : DistribLattice (hilbertLanguage.Congruence A) :=
    { (inferInstance : Lattice (hilbertLanguage.Congruence A)) with
      le_sup_inf := hilbertCongr_le_sup_inf A }
  let _ := Classical.decEq (hilbertLanguage.Congruence A)
  have hfin_inf : (Finset.univ.image c).inf id = ⨅ i, c i := by
    rw [Finset.inf_image]
    exact le_antisymm (le_iInf fun i ↦ Finset.inf_le (Finset.mem_univ i))
      (Finset.le_inf fun i _ ↦ iInf_le c i)
  rw [← hfin_inf] at hle
  obtain ⟨P, hP, hPμ⟩ := (μ.2.infIrred).finset_inf_le_iff.mp hle
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
  exact ⟨i, hPμ⟩

private lemma satisfies_boundedWidth_quotient_false
    (Q : Bundled.{w} hilbertLanguage.Structure) (hQHi : Q ∈ varHi.{w})
    (hQSI : IsSubdirectlyIrreducible hilbertLanguage Q) {k : ℕ}
    (hQw : cmPosetBoundedWidth Q k) {op : Q} (hop : IsOpremum hilbertOneTerm Q op)
    (a : Fin (k + 1) → Q)
    (hq : ∀ i : Fin (k + 1),
      (hilbertImpTerm (boundedWidthQTerm k i) (Term.var (Fin.last (k + 1)))).realize
        (Fin.snoc a op) = oneVal hilbertOneTerm Q) : False := by
  rcases Q with ⟨Q, qstr⟩
  obtain ⟨instQ, rfl⟩ := exists_hilbertStr qstr (mem_varHi_iff.mp hQHi)
  let _ := hilbertStructure Q
  have hop_ne_top : op ≠ (⊤ : Q) := oneVal_hi Q ▸ ((isOpremum_iff _ _ _).mp hop).1
  have hq_imp : ∀ i : Fin (k + 1), (boundedWidthQTerm k i).realize (Fin.snoc a op) ⇨ op = ⊤ :=
    fun i ↦ by
      have hi := hq i
      rw [realize_hilbertImpTerm, Term.realize_var, Fin.snoc_last, oneVal_hi Q] at hi
      exact hi
  let Fq : Fin (k + 1) → HilbertFilter Q :=
    fun i ↦ HilbertFilter.closure {u : Q | ∃ j : Fin (k + 1), j ≠ i ∧ a j = u}
  have ha_not_mem : ∀ i : Fin (k + 1), a i ∉ Fq i := fun i hi ↦ by
    obtain ⟨L, hL, hLi⟩ := HilbertFilter.mem_closure_iff.mp hi
    have hsub : L ⊆ ((List.finRange (k + 1)).filter (· != i)).map a := fun u hu ↦ by
      obtain ⟨j, hij, rfl⟩ := hL u hu
      exact List.mem_map.mpr
        ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, bne_iff_ne.mpr hij⟩, rfl⟩
    have hle := HilbertAlgebra.hilbertLe_foldr_himp_of_subset hsub (a i)
    rw [HilbertAlgebra.hilbertLe_iff, hLi, HilbertAlgebra.top_himp] at hle
    have hq_eq : (boundedWidthQTerm k i).realize (Fin.snoc a op) = (⊤ : Q) := by
      rw [realize_boundedWidthQTerm]
      simp only [Fin.snoc_castSucc]
      exact hle
    have hbot := hq_imp i
    rw [hq_eq, HilbertAlgebra.top_himp] at hbot
    exact hop_ne_top hbot
  have hex_cm : ∀ i : Fin (k + 1), ∃ μ : CmPoset hilbertLanguage Q,
      (∀ x ∈ Fq i, μ.1 (oneVal hilbertOneTerm Q) x) ∧ ¬ μ.1 (oneVal hilbertOneTerm Q) (a i) :=
    fun i ↦ exists_cm_filter_subset_not_mem_hilbert (Fq i) (ha_not_mem i)
  choose μ hμ_in hμ_not using hex_cm
  have hpw : Pairwise fun i j : Fin (k + 1) ↦ ¬ (μ i ≤ μ j) := fun i j hij hle ↦ by
    have hmem : a j ∈ Fq i := HilbertFilter.subset_closure _ ⟨j, hij.symm, rfl⟩
    exact hμ_not j (hle (hμ_in i (a j) hmem))
  have hbot_cm : IsCompletelyMeetIrred (⊥ : hilbertLanguage.Congruence Q) :=
    isSubdirectlyIrreducible_iff.mp hQSI
  have hm := hQw (k + 1) μ ⟨⊥, hbot_cm⟩ (fun _ ↦ Subtype.mk_le_mk.mpr bot_le) hpw
  omega

private lemma satisfies_boundedWidth_of_cmPosetBoundedWidth
    {A : Bundled.{w} hilbertLanguage.Structure} (hA : A ∈ varHi.{w}) (k : ℕ)
    (hw : cmPosetBoundedWidth A k) :
    SatisfiesEquation A (boundedWidthTerm k) hilbertOneTerm := by
  rcases A with ⟨A, astr⟩
  obtain ⟨instA, rfl⟩ := exists_hilbertStr astr (mem_varHi_iff.mp hA)
  let _ := hilbertStructure A
  rw [satisfiesEquation_iff]
  intro v
  by_contra hne
  rw [realize_boundedWidthTerm, realize_hilbertOneTerm] at hne
  let c : A := v (Fin.last (k + 1))
  let S₀ : Set A := Set.range (fun i : Fin (k + 1) ↦ (boundedWidthQTerm k i).realize v ⇨ c)
  let F : HilbertFilter A := HilbertFilter.closure S₀
  have hc_not_F : c ∉ F := fun hcF ↦ by
    obtain ⟨L, hLS, hLc⟩ := HilbertFilter.mem_closure_iff.mp hcF
    have hsub : L ⊆ (List.finRange (k + 1)).map
        (fun i ↦ (boundedWidthQTerm k i).realize v ⇨ c) := fun x hx ↦ by
      obtain ⟨i, rfl⟩ := hLS x hx
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    have hle := HilbertAlgebra.hilbertLe_foldr_himp_of_subset hsub c
    rw [HilbertAlgebra.hilbertLe_iff, hLc, HilbertAlgebra.top_himp] at hle
    exact hne hle
  have hnot_cong : ¬ hilbertFilterOrderIsoCongruence A F (oneVal hilbertOneTerm A) c := fun h ↦ by
    rw [oneVal_hi A, hilbertFilterOrderIsoCongruence_rel, HilbertAlgebra.top_himp] at h
    exact hc_not_F h.1
  obtain ⟨ν₀, hν₀⟩ := Congruence.exists_maximal_ge_not_rel hnot_cong
  let ν : CmPoset hilbertLanguage A :=
    ⟨ν₀, Congruence.isCompletelyMeetIrred_of_maximal_ge_not_rel hν₀⟩
  let Q : Bundled.{w} hilbertLanguage.Structure :=
    Bundled.of (c := hilbertLanguage.Structure) ν.1.Quotient
  have hQHi : Q ∈ varHi.{w} := isEquationalVariety_varHi.quotient_mem hA ν.1
  have hQSI : IsSubdirectlyIrreducible hilbertLanguage Q :=
    Congruence.isSubdirectlyIrreducible_quotient_iff.mpr ν.2
  have hQw : cmPosetBoundedWidth Q k := fun m f lb hlb hpw ↦
    hw m (cmPosetLift ν.1 ∘ f) (cmPosetLift ν.1 lb)
      (fun i ↦ (cmPosetLift ν.1).monotone (hlb i))
      (fun i j hij hle ↦ hpw hij ((cmPosetLift ν.1).le_iff_le.mp hle))
  obtain ⟨op, hop⟩ := (lemma_1_fregean_si hilbertOneTerm isFregean_varHi hQHi).mp hQSI
  have hν_S : ν ∈ cmMapSSet hilbertLanguage hilbertOneTerm c := by
    have hν_max := Congruence.maximal_not_rel_of_maximal_ge_not_rel hν₀
    rw [mem_cmMapSSet_iff]
    exact le_antisymm
      (sup_le (lt_cmCover ν).le
        (le_sup_right.trans
          (Congruence.sup_principal_le_of_maximal_not_rel hν_max (lt_cmCover ν))))
      (cmCover_le_of_lt (Congruence.lt_sup_principal_of_not_rel hν₀.prop.2))
  have hqc_op : ν.1.quotMk c = op :=
    (mem_cmMapSSet_iff_quotMk_eq_opremum hilbertOneTerm isEquationalVariety_varHi
      isFregean_varHi hA ν hop c).mp hν_S
  let a : Fin (k + 1) → ν.1.Quotient := fun i ↦ ν.1.quotMk (v i.castSucc)
  have hsnoc : (ν.1.quotMk ∘ v) = Fin.snoc a op := funext fun j ↦ by
    induction j using Fin.lastCases with
    | last => simpa [c] using hqc_op
    | cast i => simp [a]
  have hq : ∀ i : Fin (k + 1),
      (hilbertImpTerm (boundedWidthQTerm k i) (Term.var (Fin.last (k + 1)))).realize
        (Fin.snoc a op) = oneVal hilbertOneTerm ν.1.Quotient := fun i ↦ by
    have hmemF : (boundedWidthQTerm k i).realize v ⇨ c ∈ F :=
      HilbertFilter.subset_closure S₀ ⟨i, rfl⟩
    have hrelF : hilbertFilterOrderIsoCongruence A F (oneVal hilbertOneTerm A)
        ((boundedWidthQTerm k i).realize v ⇨ c) := by
      rw [oneVal_hi A, hilbertFilterOrderIsoCongruence_rel, HilbertAlgebra.top_himp,
        HilbertAlgebra.himp_top]
      exact ⟨hmemF, F.top_mem⟩
    have hrelν := hν₀.prop.1 hrelF
    have hq_top : ν.1.quotMk ((boundedWidthQTerm k i).realize v ⇨ c) =
        oneVal hilbertOneTerm ν.1.Quotient := by
      rw [← HomClass.map_oneVal ν.1.quotMk hilbertOneTerm]
      exact Congruence.quotMk_eq_iff.mpr (ν.1.symm hrelν)
    rw [← hsnoc, HomClass.realize_term ν.1.quotMk, realize_hilbertImpTerm, Term.realize_var]
    exact hq_top
  exact satisfies_boundedWidth_quotient_false Q hQHi hQSI hQw hop a hq

private lemma not_satisfies_boundedWidth_of_finite_opremum_antichain {B : Type w}
    [HilbertAlgebra B] [Finite B] {k : ℕ} (opB : B) (hopB_ne : opB ≠ ⊤)
    (hle_opB : ∀ x : B, x ≠ ⊤ → x ⇨ opB = ⊤)
    (ν : Fin (k + 1) → @CmPoset hilbertLanguage B (hilbertStructure B))
    (hν_pw : Pairwise fun i j : Fin (k + 1) ↦ ¬ (ν i ≤ ν j)) :
    ¬ @SatisfiesEquation hilbertLanguage B (hilbertStructure B) _
        (boundedWidthTerm k) hilbertOneTerm := by
  let _ := hilbertStructure B
  have hex_b : ∀ i : Fin (k + 1), ∃ b : B, cmMapS B b = AcAlg.singleton (ν i) := fun i ↦ by
    have hmem : AcAlg.singleton (ν i) ∈ cmMapS B '' irrElements B := by
      rw [thm_repres_singleton B]; exact ⟨ν i, rfl⟩
    obtain ⟨b, _, hb⟩ := hmem
    exact ⟨b, hb⟩
  choose b hb using hex_b
  have hb_ne_top : ∀ i : Fin (k + 1), b i ≠ ⊤ := fun i heq ↦ by
    have h := hb i
    rw [heq, cmMapS_top] at h
    have hmem : ν i ∈ ((⊤ : AcAlg (@CmPoset hilbertLanguage B (hilbertStructure B))) : Set _) :=
      h ▸ AcAlg.mem_singleton_iff.mpr rfl
    rw [AcAlg.coe_top] at hmem
    exact hmem
  have hb_himp_eq : ∀ i j : Fin (k + 1), i ≠ j → b j ⇨ b i = b i := fun i j hij ↦ by
    apply cmMapS_injective B
    rw [cmMapS_himp, hb j, hb i]
    classical
    rw [AcAlg.himp_singleton_singleton, ite_eq_right_iff]
    intro hle
    exact absurd hle (hν_pw hij)
  have hb_q : ∀ i : Fin (k + 1),
      (boundedWidthQTerm k i).realize (Fin.snoc b opB) = b i := fun i ↦ by
    rw [realize_boundedWidthQTerm]
    simp_rw [Fin.snoc_castSucc]
    refine foldr_himp_eq_self_of_forall_himp fun x hx ↦ ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have hij : i ≠ j := by
      simp only [List.mem_filter, List.mem_finRange, bne_iff_ne, true_and] at hj
      exact hj.symm
    exact hb_himp_eq i j hij
  intro hsat
  have hsatB := (satisfiesEquation_iff.mp hsat) (Fin.snoc b opB)
  rw [realize_boundedWidthTerm, realize_hilbertOneTerm, Fin.snoc_last] at hsatB
  have hfold : ((List.finRange (k + 1)).map (fun i ↦
      (boundedWidthQTerm k i).realize (Fin.snoc b opB) ⇨ opB)).foldr (· ⇨ ·) opB = opB := by
    refine foldr_himp_eq_self_of_forall_eq_top (fun z hz ↦ ?_) opB
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    rw [hb_q i, hle_opB (b i) (hb_ne_top i)]
  rw [hfold] at hsatB
  exact hopB_ne hsatB

private lemma not_satisfies_boundedWidth_of_struct_eq {B : Type w} [HilbertAlgebra B]
    [Finite B] {s : hilbertLanguage.Structure B} (hs : @hilbertStructure B _ = s)
    {k : ℕ} (opB : B) (hopB_ne : opB ≠ ⊤) (hle_opB : ∀ x : B, x ≠ ⊤ → x ⇨ opB = ⊤)
    (ν : Fin (k + 1) → @CmPoset hilbertLanguage B s)
    (hν_pw : Pairwise fun i j : Fin (k + 1) ↦ ¬ (ν i ≤ ν j)) :
    ¬ @SatisfiesEquation hilbertLanguage B s _ (boundedWidthTerm k) hilbertOneTerm := by
  subst hs
  exact not_satisfies_boundedWidth_of_finite_opremum_antichain opB hopB_ne hle_opB ν hν_pw

private lemma cmPosetBoundedWidth_si_contradiction {D : Type w} [HilbertAlgebra D] {k : ℕ}
    (hDSI : @IsSubdirectlyIrreducible hilbertLanguage D (hilbertStructure D))
    (hDBk : @SatisfiesEquation hilbertLanguage D (hilbertStructure D) _
      (boundedWidthTerm k) hilbertOneTerm)
    (μ : Fin (k + 1) → @CmPoset hilbertLanguage D (hilbertStructure D))
    (hμ_pw : Pairwise fun i j ↦ ¬ (μ i ≤ μ j)) : False := by
  let _ := hilbertStructure D
  have hDHi : Bundled.of (c := hilbertLanguage.Structure) D ∈ varHi.{w} :=
    mem_varHi_iff.mpr (instIsHilbertStructureOfHilbertStructure D)
  have hreg : IsOneRegularOn hilbertLanguage hilbertOneTerm D := isOneRegularOn_hilbertAlgebra D
  have hex_a : ∀ i : Fin (k + 1), ∃ a : D,
      (∀ j : Fin (k + 1), j ≠ i → (μ j).1 (oneVal hilbertOneTerm D) a) ∧
        ¬ (μ i).1 (oneVal hilbertOneTerm D) a := fun i ↦ by
    let M : hilbertLanguage.Congruence D := ⨅ r : Fin k, (μ (i.succAbove r)).1
    have hnot_le : ¬ M ≤ (μ i).1 := fun hM ↦ by
      obtain ⟨r, hr⟩ := hilbertCongr_iInf_le_of_isCompletelyMeetIrred hDHi (μ i)
        (fun r : Fin k ↦ (μ (i.succAbove r)).1) hM
      exact hμ_pw (i.succAbove_ne r) hr
    have hnot_imp : ¬ ∀ x : D, M (oneVal hilbertOneTerm D) x →
        (μ i).1 (oneVal hilbertOneTerm D) x :=
      fun hall ↦ hnot_le (isOneRegularOn_iff_le.mp hreg M (μ i).1 hall)
    push Not at hnot_imp
    obtain ⟨a, haM, hai⟩ := hnot_imp
    refine ⟨a, fun j hj ↦ ?_, hai⟩
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj
    exact (iInf_le (fun r : Fin k ↦ (μ (i.succAbove r)).1) r : M ≤ _) haM
  choose a ha_in ha_not using hex_a
  obtain ⟨(op : D), hop⟩ := (lemma_1_fregean_si hilbertOneTerm isFregean_varHi hDHi).mp hDSI
  let B : hilbertLanguage.Substructure D :=
    Substructure.closure hilbertLanguage ({op} ∪ Set.range a)
  have hB_fin : Finite B :=
    (isLocallyFiniteClass_varHi ⟨D, hilbertStructure D⟩ hDHi ({op} ∪ Set.range a)
      ((Set.finite_singleton op).union (Set.finite_range a))).to_subtype
  have hBBk : SatisfiesEquation B (boundedWidthTerm k) hilbertOneTerm :=
    B.subtype.satisfiesEquation hDBk
  have htopB : (⊤ : D) ∈ B := by
    simpa [CompatibleHilbert.funMap_one] using
      B.fun_mem (HilbertOp.one : hilbertLanguage.Functions 0) Fin.elim0 fun i ↦ Fin.elim0 i
  have himpB (x y : B) : x.1 ⇨ y.1 ∈ B := by
    simpa [CompatibleHilbert.funMap_imp] using
      B.fun_mem (HilbertOp.imp : hilbertLanguage.Functions 2) ![x.1, y.1]
        (fun r ↦ by fin_cases r <;> [exact x.2; exact y.2])
  let instB : HilbertAlgebra B :=
    { top := ⟨⊤, htopB⟩
      himp x y := ⟨x.1 ⇨ y.1, himpB x y⟩
      himp_self _ := Subtype.ext (HilbertAlgebra.himp_self _)
      top_himp _ := Subtype.ext (HilbertAlgebra.top_himp _)
      himp_distrib _ _ _ := Subtype.ext (HilbertAlgebra.himp_distrib _ _ _)
      himp_comm_antisymm _ _ := Subtype.ext (HilbertAlgebra.himp_comm_antisymm _ _) }
  have hBstr : @hilbertStructure B instB = inferInstanceAs (hilbertLanguage.Structure B) :=
    structure_ext fun {n} f xs ↦ match n, f with
      | 0, .one => Subtype.ext (CompatibleHilbert.funMap_one (fun r ↦ (xs r).1)).symm
      | 2, .imp => Subtype.ext (CompatibleHilbert.funMap_imp (fun r ↦ (xs r).1)).symm
  let aB : Fin (k + 1) → B := fun i ↦ ⟨a i, Substructure.subset_closure (Or.inr ⟨i, rfl⟩)⟩
  let opB : B := ⟨op, Substructure.subset_closure (Or.inl rfl)⟩
  have hex_ν : ∀ i : Fin (k + 1), ∃ ν : CmPoset hilbertLanguage B,
      (∀ j : Fin (k + 1), j ≠ i → ν.1 (oneVal hilbertOneTerm B) (aB j)) ∧
        ¬ ν.1 (oneVal hilbertOneTerm B) (aB i) := fun i ↦ by
    let c₀ : hilbertLanguage.Congruence B := (μ i).1.restrict B
    have hnot : ¬ c₀ (oneVal hilbertOneTerm B) (aB i) := by
      rw [Congruence.restrict_rel]
      change ¬ (μ i).1 (B.subtype (oneVal hilbertOneTerm B)) (B.subtype (aB i))
      rw [HomClass.map_oneVal B.subtype hilbertOneTerm]
      exact ha_not i
    obtain ⟨ν₀, hν₀⟩ := Congruence.exists_maximal_ge_not_rel hnot
    refine ⟨⟨ν₀, Congruence.isCompletelyMeetIrred_of_maximal_ge_not_rel hν₀⟩,
      fun j hj ↦ ?_, hν₀.prop.2⟩
    apply hν₀.prop.1
    rw [Congruence.restrict_rel]
    change (μ i).1 (B.subtype (oneVal hilbertOneTerm B)) (B.subtype (aB j))
    rw [HomClass.map_oneVal B.subtype hilbertOneTerm]
    exact ha_in j i hj.symm
  choose ν hν_in hν_not using hex_ν
  have hν_pw : Pairwise fun i j : Fin (k + 1) ↦ ¬ (ν i ≤ ν j) := fun i j hij hle ↦
    hν_not j (hle (hν_in i j hij.symm))
  have hop_ne : op ≠ (⊤ : D) := oneVal_hi D ▸ ((isOpremum_iff _ _ _).mp hop).1
  have hopB_ne : opB ≠ @Top.top B instB.toTop := fun heq ↦
    hop_ne (congrArg Subtype.val heq)
  have hle_opB : ∀ x : B, x ≠ @Top.top B instB.toTop →
      @HImp.himp B instB.toHImp x opB = @Top.top B instB.toTop := fun x hx ↦ by
    have hxD : (x : D) ≠ (⊤ : D) := fun heq ↦ hx (Subtype.ext heq)
    have hcong := ((isOpremum_iff _ _ _).mp hop).2 (x : D) (oneVal_hi D ▸ hxD)
    exact Subtype.ext ((congLe_hilbertAlgebra_iff (x : D) op).mp hcong)
  exact @not_satisfies_boundedWidth_of_struct_eq B instB hB_fin inferInstance hBstr k
    opB hopB_ne hle_opB ν hν_pw hBBk

private lemma cmPosetBoundedWidth_si_bundled_contradiction
    (D : Bundled.{w} hilbertLanguage.Structure) (hDHi : D ∈ varHi.{w}) {k : ℕ}
    (hDSI : IsSubdirectlyIrreducible hilbertLanguage D)
    (hDBk : SatisfiesEquation D (boundedWidthTerm k) hilbertOneTerm)
    (μ : Fin (k + 1) → CmPoset hilbertLanguage D)
    (hμ_pw : Pairwise fun i j ↦ ¬ (μ i ≤ μ j)) : False := by
  rcases D with ⟨D, dstr⟩
  obtain ⟨instD, rfl⟩ := exists_hilbertStr dstr (mem_varHi_iff.mp hDHi)
  exact cmPosetBoundedWidth_si_contradiction hDSI hDBk μ hμ_pw

private lemma cmPosetBoundedWidth_of_varHbk {k : ℕ}
    {A : Bundled.{w} hilbertLanguage.Structure} (hA : A ∈ varHbk.{w} k) :
    cmPosetBoundedWidth A k := by
  have ⟨hAHi, hABk⟩ := mem_varHbk_iff.mp hA
  intro m f lb hlb hpw
  by_contra hm
  have hkm : k + 1 ≤ m := Nat.lt_of_not_ge hm
  let D : Bundled.{w} hilbertLanguage.Structure :=
    Bundled.of (c := hilbertLanguage.Structure) lb.1.Quotient
  have hDHi : D ∈ varHi.{w} := isEquationalVariety_varHi.quotient_mem hAHi lb.1
  have hDBk : SatisfiesEquation D (boundedWidthTerm k) hilbertOneTerm :=
    SatisfiesEquation.of_surjective lb.1.quotMk lb.1.quotMk_surjective hABk
  have hDSI : IsSubdirectlyIrreducible hilbertLanguage D :=
    Congruence.isSubdirectlyIrreducible_quotient_iff.mpr lb.2
  let μ : Fin (k + 1) → CmPoset hilbertLanguage D := fun i ↦
    ⟨lb.1.correspondence ⟨(f (i.castLE hkm)).1, hlb (i.castLE hkm)⟩,
      isCompletelyMeetIrred_correspondence lb.1 (hlb (i.castLE hkm)) (f (i.castLE hkm)).2⟩
  have hμ_pw : Pairwise fun i j : Fin (k + 1) ↦ ¬ (μ i ≤ μ j) := fun i j hij hle ↦ by
    have hle1 : lb.1.correspondence ⟨(f (i.castLE hkm)).1, hlb (i.castLE hkm)⟩ ≤
        lb.1.correspondence ⟨(f (j.castLE hkm)).1, hlb (j.castLE hkm)⟩ := hle
    have hle2 : (⟨(f (i.castLE hkm)).1, hlb (i.castLE hkm)⟩ : {x // lb.1 ≤ x}) ≤
        ⟨(f (j.castLE hkm)).1, hlb (j.castLE hkm)⟩ :=
      (lb.1.correspondence).map_rel_iff.mp hle1
    have hle3 : (f (i.castLE hkm)).1 ≤ (f (j.castLE hkm)).1 := Subtype.coe_le_coe.mpr hle2
    exact hpw (Fin.castLE_injective hkm |>.ne hij) (Subtype.coe_le_coe.mp hle3)
  exact cmPosetBoundedWidth_si_bundled_contradiction D hDHi hDSI hDBk μ hμ_pw

/-- **Bounded Width Characterization (`varHbk`)**: for `A ∈ varHi`, `A ∈ varHbk k` iff every
antichain in `CmPoset hilbertLanguage A` with a common lower bound has size at most `k`. -/
theorem mem_varHbk_iff_cmPosetBoundedWidth {A : Bundled.{w} hilbertLanguage.Structure}
    (hA : A ∈ varHi.{w}) (k : ℕ) : A ∈ varHbk.{w} k ↔ cmPosetBoundedWidth A k :=
  ⟨cmPosetBoundedWidth_of_varHbk,
    fun hw ↦ mem_varHbk_iff.mpr ⟨hA, satisfies_boundedWidth_of_cmPosetBoundedWidth hA k hw⟩⟩

private lemma cmPosetBoundedWidth_brouwerian_aux {B : Type w} [BrouwerianSemilattice B] (k : ℕ) :
    let _ := @hilbertStructure B BrouwerianSemilattice.toHilbertAlgebra
    let _ := brouwerianStructure B
    cmPosetBoundedWidth B k ↔
      ∀ (m : ℕ) (f : Fin m → CmPoset brouwerianLanguage B) (lb : CmPoset brouwerianLanguage B),
        (∀ i, lb ≤ f i) → (Pairwise fun i j ↦ ¬ (f i ≤ f j)) → m ≤ k := by
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  let e := cmPosetReductOrderIso B
  exact ⟨fun h m f lb hlb hpw ↦ h m (e ∘ f) (e lb)
      (fun i ↦ e.monotone (hlb i)) (fun i j hij hle ↦ hpw hij (e.le_iff_le.mp hle)),
    fun h m f lb hlb hpw ↦ h m (e.symm ∘ f) (e.symm lb)
      (fun i ↦ e.symm.monotone (hlb i)) (fun i j hij hle ↦ hpw hij (e.symm.le_iff_le.mp hle))⟩

/-- For `B ∈ varBr`, `cmPosetBoundedWidth (brouwerianToHilbert B) k` agrees with the bounded-width
condition on `CmPoset brouwerianLanguage B`. -/
theorem cmPosetBoundedWidth_brouwerianToHilbert_iff
    {B : Bundled.{w} brouwerianLanguage.Structure} (hB : B ∈ varBr.{w}) (k : ℕ) :
    cmPosetBoundedWidth (brouwerianToHilbert B) k ↔
      ∀ (m : ℕ) (f : Fin m → CmPoset brouwerianLanguage B) (lb : CmPoset brouwerianLanguage B),
        (∀ i, lb ≤ f i) → (Pairwise fun i j ↦ ¬ (f i ≤ f j)) → m ≤ k := by
  rcases B with ⟨B, bstr⟩
  let instB : BrouwerianSemilattice B :=
    @brouwerianSemilatticeOfStructure B bstr (mem_varBr_iff.mp hB)
  have hBstr : @brouwerianStructure B instB = bstr :=
    @brouwerianStructure_brouwerianSemilatticeOfStructure B bstr (mem_varBr_iff.mp hB)
  have h_aux := @cmPosetBoundedWidth_brouwerian_aux B instB k
  change @cmPosetBoundedWidth B (@brouwerianHilbertReductStr B bstr) k ↔
    ∀ (m : ℕ) (f : Fin m → @CmPoset brouwerianLanguage B bstr)
      (lb : @CmPoset brouwerianLanguage B bstr),
      (∀ i, lb ≤ f i) → (Pairwise fun i j ↦ ¬ (f i ≤ f j)) → m ≤ k
  rw [← hBstr, brouwerianHilbertReductStr_eq_hilbertStructure]
  exact h_aux

/-- **Bounded Width Characterization (`varBrBk`)**: for `B ∈ varBr`, `B ∈ varBrBk k` iff
`cmPosetBoundedWidth (brouwerianToHilbert B) k`. -/
theorem mem_varBrBk_iff_cmPosetBoundedWidth {B : Bundled.{w} brouwerianLanguage.Structure}
    (hB : B ∈ varBr.{w}) (k : ℕ) :
    B ∈ varBrBk.{w} k ↔ cmPosetBoundedWidth (brouwerianToHilbert B) k := by
  have hsat : SatisfiesEquation B (boundedWidthTermBr k) brouwerianOneTerm ↔
      SatisfiesEquation (brouwerianToHilbert B) (boundedWidthTerm k) hilbertOneTerm := by
    refine forall_congr' fun v ↦ ?_
    rw [boundedWidthTermBr_def, ← realize_reductHilbertTerm, ← realize_hilbertOneTerm_reduct]
    rfl
  rw [mem_varBrBk_iff, and_iff_right hB, hsat,
    ← mem_varHbk_iff_cmPosetBoundedWidth (mem_varHi_brouwerianToHilbert hB) k, mem_varHbk_iff]
  exact (and_iff_right (mem_varHi_brouwerianToHilbert hB)).symm

end BoundedWidthCharacterization

end Papers.arxiv_2607_18852
