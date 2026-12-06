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
public import Papers.arxiv_2607_18852.AntichainRepresentation
public import Papers.arxiv_2607_18852.BoundedHeightAndWidth
public import Papers.arxiv_2607_18852.LayerPoset
public import Papers.arxiv_2607_18852.FreeExtension
public import Papers.arxiv_2607_18852.SubvarietyLattice
public import Papers.arxiv_2607_18852.LayerPosetZero
public import Papers.arxiv_2607_18852.ZeroQuotientAndInterlacing
public import Papers.arxiv_2607_18852.FreeHilbertAlgebras
public import Papers.arxiv_2607_18852.FreeBrouwerianAndBounds

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Card

/-!
# Free Algebras in Varieties of Bounded Height (`arXiv:2607.18852v1`)

Formalization of Section 8.1 (zero-expanded bounded-height/width varieties, subvariety bridges,
`thm:free-Hik` for `Hi` and `Ho`, and repaired `thm:free-Brk` using $(H_k)$ rather than $(B_k)$)
of Kowalski and Słomczyńska, *A generic construction of free algebras in varieties of Hilbert
algebras and Brouwerian semilattices* (`arXiv:2607.18852v1`), over canonical `Mathlib` and
`PaperLib` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

universe u v w

open CategoryTheory (Bundled)
open FirstOrder (Language)
open FirstOrder.Language
open scoped FirstOrder

namespace Papers.arxiv_2607_18852

open Order (HilbertAlgebra BrouwerianSemilattice HilbertFilter HilbertCongruence)

/-! ### Local Helpers -/

section LocalHelpers

private lemma structure_ext_local {L : Language.{u, v}} {A : Type w} [L.IsAlgebraic]
    {s₁ s₂ : L.Structure A} (h : ∀ {n} (f : L.Functions n) x, s₁.funMap f x = s₂.funMap f x) :
    s₁ = s₂ := by
  cases s₁; cases s₂; congr <;> [funext n f x; funext n r]; exacts [h f x, isEmptyElim r]

private lemma realize_liftHilbertTermToZero_one {α : Type*} {A : Type w}
    [hilbertZeroLanguage.Structure A] (v : α → A) :
    (liftHilbertTermToZero hilbertOneTerm).realize v =
      (hilbertZeroOneTerm : hilbertZeroLanguage.Term α).realize v := by
  let _ := hilbertZeroToHilbertStr A
  rw [← realize_liftHilbertTermToZero (A := A) hilbertOneTerm v, hilbertOneTerm_def,
    hilbertZeroOneTerm_def]
  exact Term.realize_constants.trans <| (congrArg (Structure.funMap (L := hilbertZeroLanguage)
    (HilbertZeroOp.one : hilbertZeroLanguage.Functions 0)) (Subsingleton.elim _ _)).trans
    Term.realize_constants.symm

private def congrStructureOrderIso {L : Language.{u, v}} {Q : Type w} {s₁ s₂ : L.Structure Q}
    (h : s₁ = s₂) : @Congruence L Q s₁ ≃o @Congruence L Q s₂ := by subst h; exact OrderIso.refl _

private def cmPosetOfCongrIso {L₁ L₂ : Language.{u, v}} {M₁ M₂ : Type w}
    [L₁.Structure M₁] [L₂.Structure M₂] (e : L₁.Congruence M₁ ≃o L₂.Congruence M₂) :
    CmPoset L₁ M₁ ≃o CmPoset L₂ M₂ where
  toFun μ := ⟨e μ.1, e.isCompletelyMeetIrred_iff.mpr μ.2⟩
  invFun ν := ⟨e.symm ν.1, e.symm.isCompletelyMeetIrred_iff.mpr ν.2⟩
  left_inv μ := Subtype.ext (e.symm_apply_apply μ.1)
  right_inv ν := Subtype.ext (e.apply_symm_apply ν.1)
  map_rel_iff' {_ _} := e.le_iff_le

private def cmPosetOfEquiv {L : Language.{u, v}} {M N : Type w}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) : CmPoset L M ≃o CmPoset L N :=
  cmPosetOfCongrIso e.congruenceOrderIso

private lemma isCompletelyMeetIrred_correspondence_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (c : L.Congruence M) (d : {d : L.Congruence M // c ≤ d}) :
    IsCompletelyMeetIrred (c.correspondence d) ↔ IsCompletelyMeetIrred d.1 := by
  refine ⟨fun hν ↦ ?_, fun hd ↦ ?_⟩ <;> rw [isCompletelyMeetIrred_iff_lt_sInf] at * <;>
    refine lt_of_le_not_ge (le_sInf fun _ h ↦ h.le) fun hs ↦ ?_
  · apply hν.not_ge; rw [← c.correspondence.symm.le_iff_le, c.correspondence.symm_apply_apply]
    refine Subtype.coe_le_coe.mp (le_trans (le_sInf fun b (hb : d.1 < b) ↦ ?_) hs)
    exact (c.correspondence.symm.monotone (sInf_le (s := {η | c.correspondence d < η})
      (c.correspondence.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr hb :
        d < ⟨b, d.2.trans hb.le⟩)))).trans_eq (c.correspondence.symm_apply_apply _)
  · have hc : c ≤ sInf {b : L.Congruence M | d.1 < b} := le_sInf fun _ hb ↦ d.2.trans hb.le
    refine hd.not_ge <| (Subtype.mk_le_mk (hx := hc) (hy := d.2)).mp <|
      c.correspondence.le_iff_le.mp <|
        le_trans (le_sInf fun η (hη : c.correspondence d < η) ↦ ?_) hs
    have hlt := c.correspondence.symm.lt_iff_lt.mpr hη
    rw [c.correspondence.symm_apply_apply] at hlt
    exact (c.correspondence.monotone (Subtype.mk_le_mk.mpr
      (sInf_le (Subtype.coe_lt_coe.mpr hlt)))).trans_eq (c.correspondence.apply_symm_apply η)

private lemma mem_classS_iff_mem_of_variety {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    {A : Bundled.{w} L.Structure} : A ∈ classS V ↔ A ∈ V :=
  ⟨fun h ↦ (isEquationalVariety_iff_closed.mp hV).2.1 h, fun h ↦ subset_classS V h⟩

private lemma posetDepth_le_iff_chain_le {P : Type*} [PartialOrder P] [Fintype P] (k : ℕ) :
    Order.posetDepth P ≤ k ↔ ∀ (m : ℕ) (f : Fin m → P), StrictMono f → m ≤ k := by
  rw [Order.posetDepth_def]
  exact ⟨fun h m f hf ↦ (le_csSup (Order.posetDepth_set_bddAbove _)
      ⟨StrictMono.card_le_fintype_card hf, f, hf⟩).trans h,
    fun h ↦ csSup_le (Order.posetDepth_set_nonempty _) fun m ⟨_, f, hf⟩ ↦ h m f hf⟩

private noncomputable def cmPosetOfSurjectiveHom {L : Language.{u, v}} [L.IsAlgebraic]
    {M N : Type w} [L.Structure M] [L.Structure N] (q : M →[L] N) (hq : Function.Surjective q) :
    CmPoset L N ≃o {μ : CmPoset L M // Congruence.ker q ≤ μ.1} :=
  let θ := Congruence.ker q
  let eQ := (Congruence.quotientKerEquivOfSurjective q hq).congruenceOrderIso
  { toFun := fun ν ↦ ⟨⟨(θ.correspondence.symm (eQ.symm ν.1)).1,
      (isCompletelyMeetIrred_correspondence_iff θ _).mp (by
        rw [θ.correspondence.apply_symm_apply]; exact eQ.symm.isCompletelyMeetIrred_iff.mpr ν.2)⟩,
      (θ.correspondence.symm (eQ.symm ν.1)).2⟩
    invFun := fun μ ↦ ⟨eQ (θ.correspondence ⟨μ.1.1, μ.2⟩),
      eQ.isCompletelyMeetIrred_iff.mpr ((isCompletelyMeetIrred_correspondence_iff θ _).mpr μ.1.2)⟩
    left_inv := fun ν ↦ Subtype.ext <| by
      change eQ (θ.correspondence (θ.correspondence.symm (eQ.symm ν.1))) = _
      rw [θ.correspondence.apply_symm_apply, eQ.apply_symm_apply]
    right_inv := fun μ ↦ Subtype.ext <| Subtype.ext <| by
      change (θ.correspondence.symm (eQ.symm (eQ (θ.correspondence ⟨μ.1.1, _⟩)))).1 = _
      rw [eQ.symm_apply_apply, θ.correspondence.symm_apply_apply]
    map_rel_iff' := fun {ν₁ ν₂} ↦ by
      change (θ.correspondence.symm (eQ.symm ν₁.1)).1 ≤
        (θ.correspondence.symm (eQ.symm ν₂.1)).1 ↔ ν₁.1 ≤ ν₂.1
      rw [← Subtype.mk_le_mk (hx := (θ.correspondence.symm _).2)
        (hy := (θ.correspondence.symm _).2), θ.correspondence.symm.le_iff_le,
        eQ.symm.le_iff_le] }

private lemma cmPosetOfSurjectiveHom_rel {L : Language.{u, v}} [L.IsAlgebraic]
    {M N : Type w} [L.Structure M] [L.Structure N] (q : M →[L] N) (hq : Function.Surjective q)
    (ν : CmPoset L N) (x y : M) :
    (cmPosetOfSurjectiveHom q hq ν).1.1 x y ↔ ν.1 (q x) (q y) := by
  let θ := Congruence.ker q; let e0 := Congruence.quotientKerEquivOfSurjective q hq
  let eQ := e0.congruenceOrderIso
  change (θ.correspondence.symm (eQ.symm ν.1)).1 x y ↔ ν.1 (q x) (q y)
  rw [Congruence.correspondence_symm_apply_coe, Congruence.comap_rel]
  dsimp only [eQ]; rw [← Equiv.congruenceOrderIso_symm, Equiv.congruenceOrderIso_apply_rel]
  change ν.1 (e0 (θ.quotMk x)) (e0 (θ.quotMk y)) ↔ _
  simp only [θ, e0, Congruence.quotientKerEquivOfSurjective_quotMk]

end LocalHelpers

/-! ### 1. Zero-Expanded Varieties of Bounded Height/Width and Subvariety Bridges -/

section BoundedZeroVarietiesAndBridges

private lemma satisfies_liftHilbertTermToZero_iff {A : Bundled.{w} hilbertZeroLanguage.Structure}
    {α : Type*} (t : hilbertLanguage.Term α) :
    SatisfiesEquation (hilbertZeroToHilbert A) t hilbertOneTerm ↔
      SatisfiesEquation A (liftHilbertTermToZero t) hilbertZeroOneTerm := by
  rcases A with ⟨A, astr⟩; let _ := astr; let _ := hilbertZeroToHilbertStr A
  change SatisfiesEquation (Bundled.mk A (hilbertZeroToHilbertStr A)) t hilbertOneTerm ↔ _
  rw [satisfiesEquation_iff, satisfiesEquation_iff]; refine forall_congr' fun v ↦ ?_
  change @Term.realize hilbertLanguage A (hilbertZeroToHilbertStr A) _ v t =
    @Term.realize hilbertLanguage A (hilbertZeroToHilbertStr A) _ v hilbertOneTerm ↔ _
  rw [realize_liftHilbertTermToZero (A := A) t v,
    realize_liftHilbertTermToZero (A := A) hilbertOneTerm v, realize_liftHilbertTermToZero_one]

/-- The variety `Ho_k` of Hilbert algebras with zero of height at most `k`. -/
def varHok (k : ℕ) : Set (Bundled.{w} hilbertZeroLanguage.Structure) :=
  zeroLiftVariety (varHik.{w} k)
theorem varHok_def (k : ℕ) : varHok.{w} k = zeroLiftVariety (varHik.{w} k) := by rfl
theorem mem_varHok_iff {A : Bundled.{w} hilbertZeroLanguage.Structure} {k : ℕ} :
    A ∈ varHok.{w} k ↔ A ∈ varHo.{w} ∧ hilbertZeroToHilbert A ∈ varHik.{w} k :=
  mem_zeroLiftVariety_iff

theorem mem_varHok_iff_satisfiesEquation {A : Bundled.{w} hilbertZeroLanguage.Structure}
    {k : ℕ} :
    A ∈ varHok.{w} k ↔ A ∈ varHo.{w} ∧
      SatisfiesEquation A (liftHilbertTermToZero (boundedHeightTerm (k + 1)))
        hilbertZeroOneTerm := by
  rw [mem_varHok_iff]; refine and_congr_right fun hA ↦ ?_
  rw [mem_varHik_iff, and_iff_right (mem_varHi_hilbertZeroToHilbert hA)]
  exact satisfies_liftHilbertTermToZero_iff _

/-- Each `varHok k` is an equational variety. -/
theorem isEquationalVariety_varHok (k : ℕ) : IsEquationalVariety (varHok.{w} k) :=
  isEquationalVariety_zeroLiftVariety (isEquationalVariety_varHik k)

/-- For `A ∈ varHo`, `A ∈ varHok k` iff every strict chain in `CmPoset hilbertZeroLanguage A`
has cardinality at most `k`. -/
theorem mem_varHok_iff_chain_le {A : Bundled.{w} hilbertZeroLanguage.Structure}
    (hA : A ∈ varHo.{w}) (k : ℕ) :
    A ∈ varHok.{w} k ↔
      ∀ (m : ℕ) (f : Fin m → CmPoset hilbertZeroLanguage A), StrictMono f → m ≤ k := by
  rw [mem_varHok_iff, and_iff_right hA,
    mem_varHik_iff_cmPosetHeightLe (mem_varHi_hilbertZeroToHilbert hA) k, cmPosetHeightLe_def]
  let e := cmPosetHoOrderIsoHi A
  exact ⟨fun h m f hf ↦ h m (e ∘ f) (e.strictMono.comp hf),
    fun h m f hf ↦ h m (e.symm ∘ f) (e.symm.strictMono.comp hf)⟩

/-- For finite `A ∈ varHo`, `A ∈ varHok k` iff
`Order.posetDepth (CmPoset hilbertZeroLanguage A) ≤ k`. -/
theorem mem_varHok_iff_posetDepth_le {A : Bundled.{w} hilbertZeroLanguage.Structure}
    (hA : A ∈ varHo.{w}) [Fintype (CmPoset hilbertZeroLanguage A)] (k : ℕ) :
    A ∈ varHok.{w} k ↔ Order.posetDepth (CmPoset hilbertZeroLanguage A) ≤ k :=
  (mem_varHok_iff_chain_le hA k).trans (posetDepth_le_iff_chain_le k).symm

/-- The variety `Bo_k` of bounded Brouwerian semilattices of height at most `k`. -/
def varBoHk (k : ℕ) : Set (Bundled.{w} brouwerianZeroLanguage.Structure) :=
  {B | B ∈ varBo.{w} ∧ brouwerianToHilbert (brouwerianZeroToBrouwerian B) ∈ varHik.{w} k}
theorem varBoHk_def (k : ℕ) : varBoHk.{w} k =
    {B | B ∈ varBo.{w} ∧ brouwerianToHilbert (brouwerianZeroToBrouwerian B) ∈ varHik.{w} k} :=
  by rfl
theorem mem_varBoHk_iff {B : Bundled.{w} brouwerianZeroLanguage.Structure} {k : ℕ} :
    B ∈ varBoHk.{w} k ↔
      B ∈ varBo.{w} ∧ brouwerianToHilbert (brouwerianZeroToBrouwerian B) ∈ varHik.{w} k := Iff.rfl

theorem varBoHk_eq_zeroLiftVarietyBr (k : ℕ) :
    varBoHk.{w} k = zeroLiftVarietyBr (varBrHk.{w} k) := by
  ext B; rw [mem_varBoHk_iff, mem_zeroLiftVarietyBr_iff]; refine and_congr_right fun hB ↦ ?_
  have hBred := mem_varBr_brouwerianZeroToBrouwerian hB
  rw [mem_varBrHk_iff_cmPosetHeightLe hBred k,
    mem_varHik_iff_cmPosetHeightLe (mem_varHi_brouwerianToHilbert hBred) k]

/-- Each `varBoHk k` is an equational variety. -/
theorem isEquationalVariety_varBoHk (k : ℕ) : IsEquationalVariety (varBoHk.{w} k) :=
  varBoHk_eq_zeroLiftVarietyBr k ▸
    isEquationalVariety_zeroLiftVarietyBr (isEquationalVariety_varBrHk k)

/-- The variety `Ho ∩ Mod(B_k)` of Hilbert algebras with zero of bounded width `k`. -/
def varHoBk (k : ℕ) : Set (Bundled.{w} hilbertZeroLanguage.Structure) :=
  zeroLiftVariety (varHbk.{w} k)
theorem varHoBk_def (k : ℕ) : varHoBk.{w} k = zeroLiftVariety (varHbk.{w} k) := by rfl
theorem mem_varHoBk_iff {A : Bundled.{w} hilbertZeroLanguage.Structure} {k : ℕ} :
    A ∈ varHoBk.{w} k ↔ A ∈ varHo.{w} ∧ hilbertZeroToHilbert A ∈ varHbk.{w} k :=
  mem_zeroLiftVariety_iff

theorem mem_varHoBk_iff_satisfiesEquation {A : Bundled.{w} hilbertZeroLanguage.Structure}
    {k : ℕ} :
    A ∈ varHoBk.{w} k ↔ A ∈ varHo.{w} ∧
      SatisfiesEquation A (liftHilbertTermToZero (boundedWidthTerm k)) hilbertZeroOneTerm := by
  rw [mem_varHoBk_iff]; refine and_congr_right fun hA ↦ ?_
  rw [mem_varHbk_iff, and_iff_right (mem_varHi_hilbertZeroToHilbert hA)]
  exact satisfies_liftHilbertTermToZero_iff _

/-- Each `varHoBk k` is an equational variety. -/
theorem isEquationalVariety_varHoBk (k : ℕ) : IsEquationalVariety (varHoBk.{w} k) :=
  isEquationalVariety_zeroLiftVariety (isEquationalVariety_varHbk k)

/-- The variety `Bo ∩ Mod(B_k)` of bounded Brouwerian semilattices of bounded width `k`. -/
def varBoBk (k : ℕ) : Set (Bundled.{w} brouwerianZeroLanguage.Structure) :=
  {B | B ∈ varBo.{w} ∧ brouwerianToHilbert (brouwerianZeroToBrouwerian B) ∈ varHbk.{w} k}
theorem varBoBk_def (k : ℕ) : varBoBk.{w} k =
    {B | B ∈ varBo.{w} ∧ brouwerianToHilbert (brouwerianZeroToBrouwerian B) ∈ varHbk.{w} k} :=
  by rfl
theorem mem_varBoBk_iff {B : Bundled.{w} brouwerianZeroLanguage.Structure} {k : ℕ} :
    B ∈ varBoBk.{w} k ↔
      B ∈ varBo.{w} ∧ brouwerianToHilbert (brouwerianZeroToBrouwerian B) ∈ varHbk.{w} k := Iff.rfl

theorem varBoBk_eq_zeroLiftVarietyBr (k : ℕ) :
    varBoBk.{w} k = zeroLiftVarietyBr (varBrBk.{w} k) := by
  ext B; rw [mem_varBoBk_iff, mem_zeroLiftVarietyBr_iff]; refine and_congr_right fun hB ↦ ?_
  have hBred := mem_varBr_brouwerianZeroToBrouwerian hB
  rw [mem_varBrBk_iff_cmPosetBoundedWidth hBred k,
    mem_varHbk_iff_cmPosetBoundedWidth (mem_varHi_brouwerianToHilbert hBred) k]

/-- Each `varBoBk k` is an equational variety. -/
theorem isEquationalVariety_varBoBk (k : ℕ) : IsEquationalVariety (varBoBk.{w} k) :=
  varBoBk_eq_zeroLiftVarietyBr k ▸
    isEquationalVariety_zeroLiftVarietyBr (isEquationalVariety_varBrBk k)

/-- Bundled `SubvarietyClass varBr` for `varBrHk k`. -/
def varBrHkSub (k : ℕ) : SubvarietyClass varBr.{w} :=
  ⟨varBrHk.{w} k, isEquationalVariety_varBrHk k, fun _ h ↦ (mem_varBrHk_iff.mp h).1⟩
/-- Bundled `SubvarietyClass varBr` for `varBrBk k`. -/
def varBrBkSub (k : ℕ) : SubvarietyClass varBr.{w} :=
  ⟨varBrBk.{w} k, isEquationalVariety_varBrBk k, fun _ h ↦ (mem_varBrBk_iff.mp h).1⟩
/-- Bundled `SubvarietyClass varBo` for `varBoHk k`. -/
def varBoHkSub (k : ℕ) : SubvarietyClass varBo.{w} :=
  ⟨varBoHk.{w} k, isEquationalVariety_varBoHk k, fun _ h ↦ (mem_varBoHk_iff.mp h).1⟩
/-- Bundled `SubvarietyClass varBo` for `varBoBk k`. -/
def varBoBkSub (k : ℕ) : SubvarietyClass varBo.{w} :=
  ⟨varBoBk.{w} k, isEquationalVariety_varBoBk k, fun _ h ↦ (mem_varBoBk_iff.mp h).1⟩

private lemma subvarietyEmbedBrHi_eq_of_freeExt (W : SubvarietyClass varBr.{w})
    (K : Set (Bundled.{w} hilbertLanguage.Structure)) (hK : IsEquationalVariety K)
    (hKsub : K ⊆ varHi.{w})
    (hiff : ∀ (A : Type w) [HilbertAlgebra A],
      let sA := hilbertStructure A; let sB := acBrouwerianStr (@CmPoset hilbertLanguage A sA)
      (@CmPoset hilbertLanguage A sA ≃o @CmPoset brouwerianLanguage (freeExtensionBr A) sB) →
        (freeExtensionBrBundled A ∈ W ↔ Bundled.mk A sA ∈ K)) :
    (subvarietyEmbedBrHi W : Set _) = K := by
  have hMain : ∀ A : Bundled.{w} hilbertLanguage.Structure, Finite A → A ∈ varHi.{w} →
      (A ∈ subvarietyEmbedBrHi W ↔ A ∈ K) := fun ⟨A, astr⟩ hfin hA ↦ by
    let _ := hfin; obtain ⟨instA, rfl⟩ := exists_hilbertStr astr (mem_varHi_iff.mp hA)
    let _ := instA; let _ := hilbertStructure A
    let _ := acBrouwerianStr (CmPoset hilbertLanguage A)
    obtain ⟨eCon⟩ := (lem_min_ext.{w, 0} A).2.1
    rw [← SetLike.mem_coe, lem_f_charact W]
    change @Bundled.of hilbertLanguage.Structure A (hilbertStructure A) ∈
        classS (brouwerianToHilbert '' W.carrier) ↔ _
    rw [mem_classS_reduct_iff_freeExtensionBr W.subset A]
    exact (mem_classS_iff_mem_of_variety W.isVariety).trans (hiff A (cmPosetOfCongrIso eCon))
  exact Set.Subset.antisymm
    (subset_of_forall_finite_si_mem (subvarietyEmbedBrHi W).isVariety hK
      (isLocallyFiniteClass_varHi.mono (subvarietyEmbedBrHi W).subset)
      fun A hA hfin _ ↦ (hMain A hfin ((subvarietyEmbedBrHi W).subset hA)).mp hA)
    (subset_of_forall_finite_si_mem hK (subvarietyEmbedBrHi W).isVariety
      (isLocallyFiniteClass_varHi.mono hKsub) fun A hA hfin _ ↦ (hMain A hfin (hKsub hA)).mpr hA)

/-- `subvarietyEmbedBrHi` sends `varBrHk k` to `varHik k`. -/
theorem subvarietyEmbedBrHi_varBrHk (k : ℕ) :
    (subvarietyEmbedBrHi (varBrHkSub.{w} k) : Set _) = varHik.{w} k :=
  subvarietyEmbedBrHi_eq_of_freeExt (varBrHkSub k) (varHik k) (isEquationalVariety_varHik k)
    (fun _ h ↦ (mem_varHik_iff.mp h).1) fun A _ e ↦ by
      let _ := hilbertStructure A; let _ := acBrouwerianStr (CmPoset hilbertLanguage A)
      have hA : Bundled.mk A (hilbertStructure A) ∈ varHi.{w} :=
        mem_varHi_iff.mpr (instIsHilbertStructureOfHilbertStructure A)
      let e' := e.trans (cmPosetOfEquiv (bundledEquivOfEq (freeExtensionBrBundled_def A).symm))
      change freeExtensionBrBundled A ∈ varBrHk.{w} k ↔ _
      rw [mem_varBrHk_iff_cmPosetHeightLe (freeExtensionBrBundled_mem_varBr A) k,
        cmPosetHeightLe_brouwerianToHilbert_iff (freeExtensionBrBundled_mem_varBr A) k,
        mem_varHik_iff_cmPosetHeightLe hA k, cmPosetHeightLe_def]
      exact ⟨fun h m f hf ↦ h m (e' ∘ f) (e'.strictMono.comp hf),
        fun h m f hf ↦ h m (e'.symm ∘ f) (e'.symm.strictMono.comp hf)⟩

/-- `subvarietyEmbedBrHi` sends `W ∩ varBrHk k` to `(subvarietyEmbedBrHi W) ∩ varHik k`. -/
theorem subvarietyEmbedBrHi_inter_varBrHk (W : SubvarietyClass varBr.{w}) (k : ℕ) :
    let W_k : SubvarietyClass varBr.{w} :=
      ⟨(W : Set _) ∩ varBrHk.{w} k,
        SubvarietyClass.isEquationalVariety_inter W.isVariety (isEquationalVariety_varBrHk k),
        Set.inter_subset_left.trans W.subset⟩
    (subvarietyEmbedBrHi W_k : Set _) = (subvarietyEmbedBrHi W : Set _) ∩ varHik.{w} k := by
  let _ := SubvarietyClass.lattice isEquationalVariety_varBr.{w}
  let _ := SubvarietyClass.lattice isEquationalVariety_varHi.{w}
  change (subvarietyEmbedBrHi (W ⊓ varBrHkSub.{w} k)).carrier = _
  rw [subvarietyEmbedBrHi_inf, ← subvarietyEmbedBrHi_varBrHk k]; rfl

/-- `subvarietyEmbedBrHi` sends `varBrBk k` to `varHbk k`. -/
theorem subvarietyEmbedBrHi_varBrBk (k : ℕ) :
    (subvarietyEmbedBrHi (varBrBkSub.{w} k) : Set _) = varHbk.{w} k :=
  subvarietyEmbedBrHi_eq_of_freeExt (varBrBkSub k) (varHbk k) (isEquationalVariety_varHbk k)
    (fun _ h ↦ (mem_varHbk_iff.mp h).1) fun A _ e ↦ by
      let _ := hilbertStructure A; let _ := acBrouwerianStr (CmPoset hilbertLanguage A)
      have hA : Bundled.mk A (hilbertStructure A) ∈ varHi.{w} :=
        mem_varHi_iff.mpr (instIsHilbertStructureOfHilbertStructure A)
      let e' := e.trans (cmPosetOfEquiv (bundledEquivOfEq (freeExtensionBrBundled_def A).symm))
      change freeExtensionBrBundled A ∈ varBrBk.{w} k ↔ _
      rw [mem_varBrBk_iff_cmPosetBoundedWidth (freeExtensionBrBundled_mem_varBr A) k,
        cmPosetBoundedWidth_brouwerianToHilbert_iff (freeExtensionBrBundled_mem_varBr A) k,
        mem_varHbk_iff_cmPosetBoundedWidth hA k, cmPosetBoundedWidth_def]
      exact ⟨fun h m f lb hlb hpw ↦ h m (e' ∘ f) (e' lb) (fun i ↦ e'.monotone (hlb i))
          (fun i j hij hle ↦ hpw hij (e'.le_iff_le.mp hle)),
        fun h m f lb hlb hpw ↦ h m (e'.symm ∘ f) (e'.symm lb) (fun i ↦ e'.symm.monotone (hlb i))
          (fun i j hij hle ↦ hpw hij (e'.symm.le_iff_le.mp hle))⟩

/-- `subvarietyEmbedBrHi` sends `W ∩ varBrBk k` to `(subvarietyEmbedBrHi W) ∩ varHbk k`. -/
theorem subvarietyEmbedBrHi_inter_varBrBk (W : SubvarietyClass varBr.{w}) (k : ℕ) :
    let W_k : SubvarietyClass varBr.{w} :=
      ⟨(W : Set _) ∩ varBrBk.{w} k,
        SubvarietyClass.isEquationalVariety_inter W.isVariety (isEquationalVariety_varBrBk k),
        Set.inter_subset_left.trans W.subset⟩
    (subvarietyEmbedBrHi W_k : Set _) = (subvarietyEmbedBrHi W : Set _) ∩ varHbk.{w} k := by
  let _ := SubvarietyClass.lattice isEquationalVariety_varBr.{w}
  let _ := SubvarietyClass.lattice isEquationalVariety_varHi.{w}
  change (subvarietyEmbedBrHi (W ⊓ varBrBkSub.{w} k)).carrier = _
  rw [subvarietyEmbedBrHi_inf, ← subvarietyEmbedBrHi_varBrBk k]; rfl

/-- `subvarietyEmbedBoHo` sends `varBoHk k` to `varHok k`. -/
theorem subvarietyEmbedBoHo_varBoHk (k : ℕ) :
    (subvarietyEmbedBoHo (varBoHkSub.{w} k) : Set _) = varHok.{w} k := by
  let W₀ : SubvarietyClass varBo.{w} :=
    ⟨zeroLiftVarietyBr (varBrHkSub.{w} k : Set _),
      isEquationalVariety_zeroLiftVarietyBr (varBrHkSub k).isVariety,
      fun _ h ↦ (mem_zeroLiftVarietyBr_iff.mp h).1⟩
  rw [show varBoHkSub.{w} k = W₀ from SubvarietyClass.ext (varBoHk_eq_zeroLiftVarietyBr k),
    subvarietyEmbedBoHo_zeroLiftVarietyBr (varBrHkSub k),
    subvarietyEmbedBrHi_varBrHk k, varHok_def]

/-- `subvarietyEmbedBoHo` sends `W₀ ∩ varBoHk k` to `(subvarietyEmbedBoHo W₀) ∩ varHok k`. -/
theorem subvarietyEmbedBoHo_inter_varBoHk (W₀ : SubvarietyClass varBo.{w}) (k : ℕ) :
    let W₀_k : SubvarietyClass varBo.{w} :=
      ⟨(W₀ : Set _) ∩ varBoHk.{w} k,
        SubvarietyClass.isEquationalVariety_inter W₀.isVariety (isEquationalVariety_varBoHk k),
        Set.inter_subset_left.trans W₀.subset⟩
    (subvarietyEmbedBoHo W₀_k : Set _) = (subvarietyEmbedBoHo W₀ : Set _) ∩ varHok.{w} k := by
  let _ := SubvarietyClass.lattice isEquationalVariety_varBo.{w}
  let _ := SubvarietyClass.lattice isEquationalVariety_varHo.{w}
  change (subvarietyEmbedBoHo (W₀ ⊓ varBoHkSub.{w} k)).carrier = _
  rw [subvarietyEmbedBoHo_inf, ← subvarietyEmbedBoHo_varBoHk k]; rfl

/-- `subvarietyEmbedBoHo` sends `varBoBk k` to `varHoBk k`. -/
theorem subvarietyEmbedBoHo_varBoBk (k : ℕ) :
    (subvarietyEmbedBoHo (varBoBkSub.{w} k) : Set _) = varHoBk.{w} k := by
  let W₀ : SubvarietyClass varBo.{w} :=
    ⟨zeroLiftVarietyBr (varBrBkSub.{w} k : Set _),
      isEquationalVariety_zeroLiftVarietyBr (varBrBkSub k).isVariety,
      fun _ h ↦ (mem_zeroLiftVarietyBr_iff.mp h).1⟩
  rw [show varBoBkSub.{w} k = W₀ from SubvarietyClass.ext (varBoBk_eq_zeroLiftVarietyBr k),
    subvarietyEmbedBoHo_zeroLiftVarietyBr (varBrBkSub k),
    subvarietyEmbedBrHi_varBrBk k, varHoBk_def]

/-- `subvarietyEmbedBoHo` sends `W₀ ∩ varBoBk k` to `(subvarietyEmbedBoHo W₀) ∩ varHoBk k`. -/
theorem subvarietyEmbedBoHo_inter_varBoBk (W₀ : SubvarietyClass varBo.{w}) (k : ℕ) :
    let W₀_k : SubvarietyClass varBo.{w} :=
      ⟨(W₀ : Set _) ∩ varBoBk.{w} k,
        SubvarietyClass.isEquationalVariety_inter W₀.isVariety (isEquationalVariety_varBoBk k),
        Set.inter_subset_left.trans W₀.subset⟩
    (subvarietyEmbedBoHo W₀_k : Set _) = (subvarietyEmbedBoHo W₀ : Set _) ∩ varHoBk.{w} k := by
  let _ := SubvarietyClass.lattice isEquationalVariety_varBo.{w}
  let _ := SubvarietyClass.lattice isEquationalVariety_varHo.{w}
  change (subvarietyEmbedBoHo (W₀ ⊓ varBoBkSub.{w} k)).carrier = _
  rw [subvarietyEmbedBoHo_inf, ← subvarietyEmbedBoHo_varBoBk k]; rfl

end BoundedZeroVarietiesAndBridges

/-! ### 2. Masting `CmPoset` Collapse and Height-Bounded Free Algebras (`thm:free-Hik`) -/

section MastingWithBotAndFreeHik

private lemma mastingCollapseHom_exists (Q : Type w) [HilbertAlgebra Q] :
    let _ := hilbertStructure Q; let _ := hilbertStructure (Masting Q)
    ∃ (c : Masting Q →[hilbertLanguage] Q), Function.Surjective c ∧
      c ⊤ = ⊤ ∧ c Masting.op = ⊤ ∧
      (∀ η : hilbertLanguage.Congruence (Masting Q), η ≠ ⊥ → Congruence.ker c ≤ η) := by
  let _ := hilbertStructure Q; let _ := hilbertStructure (Masting Q)
  let f : Masting Q → Q := fun x ↦ match x.toOption with | none => ⊤ | some a => a
  have hf_of (a : Q) : f (Masting.of a) = a := Masting.of_def a ▸ rfl
  let c : Masting Q →[hilbertLanguage] Q := ⟨f, fun {_} fn xs ↦ by
    cases fn; · rfl
    change f (xs 0 ⇨ xs 1) = f (xs 0) ⇨ f (xs 1)
    rcases Masting.eq_top_or_exists_of (xs 0) with h0 | ⟨a, h0⟩ <;>
      rcases Masting.eq_top_or_exists_of (xs 1) with h1 | ⟨b, h1⟩ <;> first
      | (simp [h0, h1, f, HilbertAlgebra.himp_self, HilbertAlgebra.top_himp,
          HilbertAlgebra.himp_top]; done)
      | (simp only [h0, h1, hf_of]; let _ := Classical.propDecidable; rw [Masting.of_himp_of]
         by_cases hab : a ⇨ b = ⊤ <;> simp only [hab, ↓reduceIte] <;> [rfl; exact hf_of _]),
    fun r _ ↦ isEmptyElim r⟩
  have hof_top : (Masting.of (⊤ : Q) : Masting Q) = Masting.op :=
    (Masting.of_def _).trans Masting.op_def.symm
  refine ⟨c, fun a ↦ ⟨Masting.of a, hf_of a⟩, rfl, hof_top ▸ hf_of ⊤, fun η hη ↦ ?_⟩
  have hη_op : η ⊤ Masting.op := by
    obtain ⟨z, hz_ne, hz_rel⟩ : ∃ z : Masting Q, z ≠ ⊤ ∧ η ⊤ z := by
      by_contra hnone; push Not at hnone; apply hη
      refine Congruence.ext fun x y ↦ ⟨fun hxy ↦ ?_,
        fun hxy ↦ (Congruence.bot_rel.mp hxy) ▸ η.refl x⟩
      rw [Congruence.bot_rel]
      have himp {u v : Masting Q} (huv : η u v) : η ⊤ (u ⇨ v) := by
        have h := η.fun_equiv (f := HilbertOp.imp) (x := ![u, u]) (y := ![u, v])
          fun i ↦ by fin_cases i <;> [exact η.refl u; exact huv]
        change η (u ⇨ u) (u ⇨ v) at h; rwa [HilbertAlgebra.himp_self] at h
      exact HilbertAlgebra.eq_of_himp_eq_top (by_contra fun h ↦ hnone (x ⇨ y) h (himp hxy))
        (by_contra fun h ↦ hnone (y ⇨ x) h (himp (η.symm hxy)))
    have h1 : oneVal hilbertOneTerm (Masting Q) = ⊤ :=
      (oneVal_def hilbertOneTerm (Masting Q)).trans (realize_hilbertOneTerm _)
    have hle_op := ((isOpremum_iff hilbertOneTerm (Masting Q) Masting.op).mp
      (isOpremum_masting_hilbert Q)).2 z (h1 ▸ hz_ne)
    rw [congLe_iff_rel, h1] at hle_op; exact (Congruence.principal_le_iff.mpr hz_rel) hle_op
  intro x y hxy; rw [Congruence.ker_rel] at hxy
  rcases Masting.eq_top_or_exists_of x with rfl | ⟨a, rfl⟩ <;>
    rcases Masting.eq_top_or_exists_of y with rfl | ⟨b, rfl⟩
  · exact η.refl ⊤
  · obtain rfl : b = ⊤ := (hxy.trans (hf_of b)).symm; exact hof_top ▸ hη_op
  · obtain rfl : a = ⊤ := (hf_of a).symm.trans hxy; exact hof_top ▸ η.symm hη_op
  · obtain rfl : a = b := (hf_of a).symm.trans (hxy.trans (hf_of b)); exact η.refl _

/-- Order isomorphism `CmPoset hilbertLanguage (Masting Q) ≃o WithBot (CmPoset hilbertLanguage Q)`
for any Hilbert algebra `Q`. -/
noncomputable def mastingCmPosetOrderIsoWithBot (Q : Type w) [HilbertAlgebra Q] :
    let _ := hilbertStructure Q; let _ := hilbertStructure (Masting Q)
    CmPoset hilbertLanguage (Masting Q) ≃o WithBot (CmPoset hilbertLanguage Q) := by
  let _ := hilbertStructure Q; let _ := hilbertStructure (Masting Q)
  let c := (mastingCollapseHom_exists Q).choose
  have hspec := (mastingCollapseHom_exists Q).choose_spec
  let eQ := cmPosetOfSurjectiveHom c hspec.1
  have hθ_ne : Congruence.ker c ≠ ⊥ := fun hbot ↦ Masting.op_ne_top.symm <|
    Congruence.bot_rel.mp <| by
      rw [← hbot, Congruence.ker_rel]; exact hspec.2.1.trans hspec.2.2.1.symm
  have hbot_cm : IsCompletelyMeetIrred (⊥ : hilbertLanguage.Congruence (Masting Q)) :=
    isSubdirectlyIrreducible_iff.mp (isSubdirectlyIrreducible_masting_hilbert Q)
  let _ := Classical.decEq (hilbertLanguage.Congruence (Masting Q))
  exact
    { toFun := fun η ↦ if h : η.1 = ⊥ then ⊥ else WithBot.some (eQ.symm ⟨η, hspec.2.2.2 η.1 h⟩)
      invFun := fun x ↦ Option.elim x ⟨⊥, hbot_cm⟩ (fun ν ↦ (eQ ν).1)
      left_inv := fun η ↦ by
        by_cases h : η.1 = ⊥
        · simpa [h] using Subtype.ext h.symm
        · simp only [h, ↓reduceDIte]; exact congrArg Subtype.val (eQ.apply_symm_apply ⟨η, _⟩)
      right_inv := fun x ↦ by
        induction x using WithBot.recBotCoe with
        | bot => exact dite_eq_left_iff.mpr fun h ↦ absurd rfl h
        | coe ν =>
          have hne : (eQ ν).1.1 ≠ ⊥ := fun hbot ↦ hθ_ne (le_bot_iff.mp (hbot ▸ (eQ ν).2))
          change (if h : (eQ ν).1.1 = ⊥ then ⊥ else WithBot.some (eQ.symm ⟨_, _⟩)) = _
          simp only [hne, ↓reduceDIte]; exact congrArg WithBot.some (eQ.symm_apply_apply ν)
      map_rel_iff' := fun {η₁ η₂} ↦ by
        by_cases h₁ : η₁.1 = ⊥ <;> by_cases h₂ : η₂.1 = ⊥
        · simp [show η₁ = η₂ from Subtype.ext (h₁.trans h₂.symm)]
        · simp [h₁, h₂, show η₁ ≤ η₂ from Subtype.mk_le_mk.mpr (h₁ ▸ bot_le)]
        · simp [h₁, h₂, show ¬ (η₁ ≤ η₂) from fun h ↦ h₁ (le_bot_iff.mp (h₂ ▸ h))]
        · change (if h : η₁.1 = ⊥ then ⊥ else WithBot.some (eQ.symm ⟨η₁, _⟩)) ≤
              (if h : η₂.1 = ⊥ then ⊥ else WithBot.some (eQ.symm ⟨η₂, _⟩)) ↔ η₁ ≤ η₂
          simp only [h₁, h₂, ↓reduceDIte, WithBot.coe_le_coe]; exact eQ.symm.le_iff_le }

/-- For finite `A ∈ varHi` and `G : UpperSet (CmPoset hilbertLanguage A)`, `CmPoset` of the
quotient by `γ = ⨅ μ ∈ G, μ.1` is order-isomorphic to `(G : Set _)`. -/
noncomputable def cmPosetQuotInfUpperSetOrderIso
    {A : Bundled.{w} hilbertLanguage.Structure} (hA : A ∈ varHi.{w})
    [Fintype (CmPoset hilbertLanguage A)] (G : UpperSet (CmPoset hilbertLanguage A)) :
    let γ := ⨅ μ ∈ (G : Set (CmPoset hilbertLanguage A)), μ.1
    CmPoset hilbertLanguage γ.Quotient ≃o (G : Set (CmPoset hilbertLanguage A)) := by
  intro γ; let _ := A.str
  have hiff : ∀ μ : CmPoset hilbertLanguage A, γ ≤ μ.1 ↔ μ ∈ G := fun μ ↦ ⟨fun hle ↦ by
    let _ := Classical.propDecidable
    let S : Finset (CmPoset hilbertLanguage A) := Finset.univ.filter (· ∈ G)
    let f : Fin S.card → hilbertLanguage.Congruence A := fun i ↦ (S.equivFin.symm i).1.1
    have hinf_eq : (⨅ i : Fin S.card, f i) = γ := le_antisymm
      (le_iInf₂ fun ν hν ↦ (iInf_le f (S.equivFin ⟨ν, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hν⟩⟩)).trans_eq (congrArg (·.1.1) (S.equivFin.symm_apply_apply _)))
      (le_iInf fun i ↦ iInf₂_le _ (Finset.mem_filter.mp (S.equivFin.symm i).2).2)
    obtain ⟨i, hi⟩ := hilbertCongr_iInf_le_of_isCompletelyMeetIrred hA μ f (hinf_eq.symm ▸ hle)
    exact G.upper hi (Finset.mem_filter.mp (S.equivFin.symm i).2).2, fun hμ ↦ iInf₂_le μ hμ⟩
  let eQ := cmPosetOfSurjectiveHom γ.quotMk γ.quotMk_surjective
  exact
    { toFun := fun ν ↦ ⟨(eQ ν).1, (hiff _).mp ((le_of_eq γ.ker_quotMk.symm).trans (eQ ν).2)⟩
      invFun := fun μ ↦ eQ.symm ⟨μ.1, (le_of_eq γ.ker_quotMk).trans ((hiff μ.1).mpr μ.2)⟩
      left_inv := fun ν ↦ eQ.symm_apply_apply ν
      right_inv := fun μ ↦ Subtype.ext <| by
        change (eQ (eQ.symm ⟨μ.1, _⟩)).1 = μ.1; rw [eQ.apply_symm_apply]
      map_rel_iff' := fun {_ _} ↦ eQ.le_iff_le }

/-- `CmPoset hilbertLanguage (Masting γ.Quotient) ≃o WithBot (G : Set _)` for finite `A ∈ varHi`.
-/
noncomputable def mastingQuotCmPosetOrderIsoWithBot
    {A : Bundled.{w} hilbertLanguage.Structure} (hA : A ∈ varHi.{w})
    [Fintype (CmPoset hilbertLanguage A)] (G : UpperSet (CmPoset hilbertLanguage A)) :
    let γ := ⨅ μ ∈ (G : Set (CmPoset hilbertLanguage A)), μ.1
    let _ := quotHilbertAlgebra hA γ; let _ := hilbertStructure (Masting γ.Quotient)
    CmPoset hilbertLanguage (Masting γ.Quotient) ≃o
      WithBot (G : Set (CmPoset hilbertLanguage A)) := by
  intro γ _ _; let _ := A.str; let _ := quotHilbertAlgebra hA γ
  let sQ := @hilbertStructure γ.Quotient (quotHilbertAlgebra hA γ)
  let e₂ := (@cmPosetOfCongrIso _ _ γ.Quotient γ.Quotient sQ γ.instStructureQuotient
    (@congrStructureOrderIso hilbertLanguage γ.Quotient sQ γ.instStructureQuotient
      (hilbertStructure_quotHilbertAlgebra hA γ))).trans (cmPosetQuotInfUpperSetOrderIso hA G)
  exact (mastingCmPosetOrderIsoWithBot γ.Quotient).trans e₂.withBotCongr

private def localHoConToHi (A : Type w) [hilbertZeroLanguage.Structure A] :
    hilbertZeroLanguage.Congruence A ≃o
      @Congruence hilbertLanguage A (hilbertZeroToHilbertStr A) :=
  let _ := hilbertZeroToHilbertStr A
  { toFun := fun c ↦ ⟨c.toSetoid, fun {n} f {_ _} h ↦ match n, f with
      | 0, .one => c.fun_equiv (f := HilbertZeroOp.one) h
      | 2, .imp => c.fun_equiv (f := HilbertZeroOp.imp) h⟩
    invFun := fun c ↦ ⟨c.toSetoid, fun {n} f {x y} h ↦ match n, f with
      | 0, .one => c.fun_equiv (f := HilbertOp.one) h
      | 0, .zero => Subsingleton.elim x y ▸ c.refl _
      | 2, .imp => c.fun_equiv (f := HilbertOp.imp) h⟩
    left_inv := fun _ ↦ Congruence.ext fun _ _ ↦ Iff.rfl
    right_inv := fun _ ↦ Congruence.ext fun _ _ ↦ Iff.rfl, map_rel_iff' := Iff.rfl }

/-- Zero-expanded `CmPoset hilbertZeroLanguage (Masting γ.Quotient) ≃o WithBot (G : Set _)` for
finite `A ∈ varHo`. -/
noncomputable def mastingQuotCmPosetHoOrderIsoWithBot
    {A : Bundled.{w} hilbertZeroLanguage.Structure} (hA : A ∈ varHo.{w})
    [Fintype (CmPoset hilbertZeroLanguage A)] (G : UpperSet (CmPoset hilbertZeroLanguage A)) :
    let γ := ⨅ μ ∈ (G : Set (CmPoset hilbertZeroLanguage A)), μ.1
    let _ := quotHilbertZeroAlgebra hA γ; let _ := quotHilbertZeroBot γ
    let _ := mastingBot (A := γ.Quotient); let _ := hilbertZeroStructure (Masting γ.Quotient)
    CmPoset hilbertZeroLanguage (Masting γ.Quotient) ≃o
      WithBot (G : Set (CmPoset hilbertZeroLanguage A)) := by
  intro γ _ _ _ _; let _ := A.str; let _ := quotHilbertZeroAlgebra hA γ
  let _ := quotHilbertZeroBot γ; let _ := mastingBot (A := γ.Quotient)
  let _ := hilbertZeroStructure (Masting γ.Quotient)
  let sA := hilbertZeroToHilbertStr (A : Type w); let sM := hilbertStructure (Masting γ.Quotient)
  let sQ := @hilbertStructure γ.Quotient (quotHilbertZeroAlgebra hA γ)
  have hMstr : @hilbertZeroToHilbertStr (Masting γ.Quotient)
      (hilbertZeroStructure (Masting γ.Quotient)) = sM :=
    @structure_ext_local hilbertLanguage (Masting γ.Quotient) _ _ _
      fun {_} f _ ↦ by cases f <;> rfl
  have hQstr : sQ = @hilbertZeroToHilbertStr γ.Quotient γ.instStructureQuotient := by
    rw [← hilbertZeroStructure_quotHilbertZeroAlgebra hA γ]
    exact @structure_ext_local hilbertLanguage γ.Quotient _ _ _ fun {_} f _ ↦ by cases f <;> rfl
  let eCon := localHoConToHi (A : Type w); let ePos := @cmPosetOfCongrIso _ _ A A _ sA eCon
  let _ : Fintype (CmPoset hilbertLanguage (hilbertZeroToHilbert A)) :=
    Fintype.ofEquiv _ ePos.toEquiv
  let G' : UpperSet (CmPoset hilbertLanguage (hilbertZeroToHilbert A)) :=
    ⟨ePos '' (G : Set _), fun _ ν hle ⟨a, ha, haν⟩ ↦ ⟨ePos.symm ν,
      G.upper (ePos.le_iff_le.mp ((ePos.apply_symm_apply ν).symm ▸ haν ▸ hle)) ha,
      ePos.apply_symm_apply ν⟩⟩
  have hγ' :
      eCon γ = ⨅ μ ∈ (G' : Set (CmPoset hilbertLanguage (hilbertZeroToHilbert A))), μ.1 := by
    change eCon (⨅ μ ∈ (G : Set (CmPoset hilbertZeroLanguage A)), μ.1) = _; simp_rw [map_iInf]
    exact le_antisymm (le_iInf₂ fun ν ⟨μ, hμ, hμν⟩ ↦ hμν ▸ iInf₂_le μ hμ)
      (le_iInf₂ fun μ hμ ↦ iInf₂_le (ePos μ) (Set.mem_image_of_mem ePos hμ))
  have hQstr' : @hilbertZeroToHilbertStr γ.Quotient γ.instStructureQuotient =
      @Congruence.instStructureQuotient hilbertLanguage A sA (eCon γ) := by
    refine @structure_ext_local hilbertLanguage γ.Quotient _ _ _ fun {n} fn xs ↦ ?_
    obtain ⟨as, rfl⟩ : ∃ as : Fin n → A, xs = fun i ↦ γ.quotMk (as i) :=
      ⟨fun i ↦ (γ.quotMk_surjective (xs i)).choose,
       funext fun i ↦ (γ.quotMk_surjective (xs i)).choose_spec.symm⟩
    cases fn <;> rfl
  let e1 := (@cmPosetOfCongrIso _ _ (Masting γ.Quotient) (Masting γ.Quotient) _
    (hilbertZeroToHilbertStr (Masting γ.Quotient)) (localHoConToHi _)).trans
    (@cmPosetOfCongrIso _ _ (Masting γ.Quotient) (Masting γ.Quotient) _ sM
      (@congrStructureOrderIso hilbertLanguage _ _ _ hMstr))
  let e2 : @CmPoset hilbertLanguage γ.Quotient sQ ≃o (G : Set (CmPoset hilbertZeroLanguage A)) :=
    (@cmPosetOfCongrIso _ _ γ.Quotient (eCon γ).Quotient sQ _
      (@congrStructureOrderIso hilbertLanguage γ.Quotient sQ _ (hQstr.trans hQstr'))).trans <| by
      rw [hγ']
      exact (cmPosetQuotInfUpperSetOrderIso (mem_varHi_hilbertZeroToHilbert hA) G').trans
        { toFun := fun ν ↦
            ⟨ePos.symm ν.1, let ⟨a, ha, haν⟩ := ν.2; (ePos.symm_apply_eq.mpr haν.symm) ▸ ha⟩
          invFun := fun μ ↦ ⟨ePos μ.1, Set.mem_image_of_mem ePos μ.2⟩
          left_inv := fun ν ↦ Subtype.ext (ePos.apply_symm_apply ν.1)
          right_inv := fun μ ↦ Subtype.ext (ePos.symm_apply_apply μ.1)
          map_rel_iff' := fun {_ _} ↦ ePos.symm.le_iff_le }
  exact (e1.trans (mastingCmPosetOrderIsoWithBot γ.Quotient)).trans e2.withBotCongr

private lemma exists_strictMono_of_withBot_layer {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype Q] {k : ℕ} {G : UpperSet Q} (e : P ≃o WithBot (G : Set Q))
    (hGne : ((G : Set Q) ∩ Order.depthLayer Q k).Nonempty) :
    ∃ g : Fin (k + 1) → P, StrictMono g := by
  obtain ⟨μ₀, hμ₀G, hμ₀d⟩ := hGne; rw [Order.mem_depthLayer_iff] at hμ₀d
  have hmem := Nat.sSup_mem (Order.posetPointDepth_set_nonempty μ₀)
    (Order.posetPointDepth_set_bddAbove μ₀)
  rw [← Order.posetPointDepth_def, hμ₀d] at hmem; obtain ⟨_, f, hle, hmono⟩ := hmem
  refine ⟨e.symm ∘ Fin.cons (⊥ : WithBot (G : Set Q))
      fun i ↦ (⟨f i, G.upper (hle i) hμ₀G⟩ : G), e.symm.strictMono.comp ?_⟩
  refine fun i j hij ↦ Fin.cases (Fin.cases (fun h ↦ (lt_irrefl _ h).elim)
    (fun _ _ ↦ WithBot.bot_lt_coe _) j) (fun i ↦ Fin.cases (fun h ↦ (Nat.not_lt_zero _ h).elim)
      (fun j h ↦ WithBot.coe_lt_coe.mpr (Subtype.mk_lt_mk.mpr
        (hmono (Fin.succ_lt_succ_iff.mp h)))) j) i hij

/-- Any upper set `G` meeting layer `P_k` makes `Masting γ.Quotient ∉ varHik k`. -/
theorem mastingQuot_not_mem_varHik_of_layer {A : Bundled.{w} hilbertLanguage.Structure}
    (hA : A ∈ varHi.{w}) [Fintype (CmPoset hilbertLanguage A)] {k : ℕ}
    (G : UpperSet (CmPoset hilbertLanguage A))
    (hGne : ((G : Set (CmPoset hilbertLanguage A)) ∩
      Order.depthLayer (CmPoset hilbertLanguage A) k).Nonempty) :
    let γ := ⨅ μ ∈ (G : Set (CmPoset hilbertLanguage A)), μ.1
    let _ := quotHilbertAlgebra hA γ; let _ := hilbertStructure (Masting γ.Quotient)
    Bundled.of (c := hilbertLanguage.Structure) (Masting γ.Quotient) ∉ varHik.{w} k := by
  intro γ _ _ hmem; let _ := A.str; let _ := quotHilbertAlgebra hA γ
  let _ := hilbertStructure (Masting γ.Quotient)
  obtain ⟨g, hg⟩ :=
    exists_strictMono_of_withBot_layer (mastingQuotCmPosetOrderIsoWithBot hA G) hGne
  have := (cmPosetHeightLe_def _ k).mp
    ((mem_varHik_iff_cmPosetHeightLe (mastingQuot_mem_varHi hA γ) k).mp hmem) (k + 1) g hg; omega

/-- Any upper set `G` meeting layer `P_k` makes `Masting γ.Quotient ∉ varHok k`. -/
theorem mastingQuot_not_mem_varHok_of_layer {A : Bundled.{w} hilbertZeroLanguage.Structure}
    (hA : A ∈ varHo.{w}) [Fintype (CmPoset hilbertZeroLanguage A)] {k : ℕ}
    (G : UpperSet (CmPoset hilbertZeroLanguage A))
    (hGne : ((G : Set (CmPoset hilbertZeroLanguage A)) ∩
      Order.depthLayer (CmPoset hilbertZeroLanguage A) k).Nonempty) :
    let γ := ⨅ μ ∈ (G : Set (CmPoset hilbertZeroLanguage A)), μ.1
    let _ := quotHilbertZeroAlgebra hA γ; let _ := quotHilbertZeroBot γ
    let _ := mastingBot (A := γ.Quotient); let _ := hilbertZeroStructure (Masting γ.Quotient)
    Bundled.of (c := hilbertZeroLanguage.Structure) (Masting γ.Quotient) ∉ varHok.{w} k := by
  intro γ _ _ _ _ hmem; let _ := A.str; let _ := quotHilbertZeroAlgebra hA γ
  let _ := quotHilbertZeroBot γ; let _ := mastingBot (A := γ.Quotient)
  let _ := hilbertZeroStructure (Masting γ.Quotient)
  obtain ⟨g, hg⟩ :=
    exists_strictMono_of_withBot_layer (mastingQuotCmPosetHoOrderIsoWithBot hA G) hGne
  have := (mem_varHok_iff_chain_le (mastingQuot_mem_varHo hA γ) k).mp hmem (k + 1) g hg; omega

private lemma posetPointDepth_orderIso_upset {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] {U : Q → Prop} (hU : ∀ x y : Q, U x → x ≤ y → U y)
    (e : P ≃o {μ : Q // U μ}) (x : P) :
    Order.posetPointDepth (e x).1 = Order.posetPointDepth x := by
  refine le_antisymm (csSup_le (Order.posetPointDepth_set_nonempty _) fun m ⟨_, f, hf⟩ ↦ ?_)
    (csSup_le (Order.posetPointDepth_set_nonempty _) fun m ⟨_, f, hf⟩ ↦ ?_)
  · exact Order.le_posetPointDepth_of_isUpperChain (f := fun i ↦ e.symm ⟨f i, hU _ _ (e x).2
      (hf.1 i)⟩) ⟨fun i ↦ (e.symm_apply_apply x).symm.trans_le
        (e.symm.monotone (Subtype.mk_le_mk.mpr (hf.1 i))),
      fun _ _ hij ↦ e.symm.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr (hf.2 hij))⟩
  · exact Order.le_posetPointDepth_of_isUpperChain (f := fun i ↦ (e (f i)).1)
      ⟨fun i ↦ Subtype.mk_le_mk.mp (e.monotone (hf.1 i)),
        fun _ _ hij ↦ Subtype.mk_lt_mk.mp (e.lt_iff_lt.mpr (hf.2 hij))⟩

private lemma posetPointDepth_le_iff_quotient_chain_le {L : Language.{0, 0}}
    {M : Type w} [L.Structure M] [Fintype (CmPoset L M)]
    (μ : CmPoset L M) (k : ℕ) :
    Order.posetPointDepth μ ≤ k ↔
      ∀ (m : ℕ) (f : Fin m → CmPoset L μ.1.Quotient), StrictMono f → m ≤ k := by
  refine ⟨fun h m f hf ↦ ?_, fun h ↦ csSup_le (Order.posetPointDepth_set_nonempty _)
      fun m ⟨_, f, hle, hf⟩ ↦ h m (fun i ↦ ⟨μ.1.correspondence ⟨(f i).1, hle i⟩,
        (isCompletelyMeetIrred_correspondence_iff μ.1 ⟨(f i).1, hle i⟩).mpr (f i).2⟩)
        fun _ _ hij ↦ μ.1.correspondence.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr (hf hij))⟩
  exact (Order.le_posetPointDepth_of_isUpperChain (x := μ) (f := fun i ↦
    ⟨(μ.1.correspondence.symm (f i).1).1, (isCompletelyMeetIrred_correspondence_iff μ.1 _).mp
      (by rw [μ.1.correspondence.apply_symm_apply]; exact (f i).2)⟩)
    ⟨fun i ↦ (μ.1.correspondence.symm (f i).1).2, fun _ _ hij ↦ Subtype.mk_lt_mk.mpr
      (Subtype.coe_lt_coe.mpr (μ.1.correspondence.symm.lt_iff_lt.mpr (hf hij)))⟩).trans h

private lemma freeAlgebra_sub_equiv {L : Language.{0, 0}} [L.IsAlgebraic]
    {V₁ V₂ : Set (Bundled.{w} L.Structure)} (_ : IsEquationalVariety V₁)
    (hV₂ : IsEquationalVariety V₂) (hsub : V₂ ⊆ V₁) (n : ℕ)
    (hMem : Bundled.of (c := L.Structure) (FreeAlgebra V₁ (ULift.{w} (Fin n))) ∈ V₂) :
    Nonempty (FreeAlgebra V₂ (ULift.{w} (Fin n)) ≃[L] FreeAlgebra V₁ (ULift.{w} (Fin n))) := by
  let f := FreeAlgebra.liftOfMem (hsub (freeAlgebra_mem_of_variety hV₂ n)) (FreeAlgebra.iot V₂ _)
  let g := FreeAlgebra.liftOfMem hMem (FreeAlgebra.iot V₁ _)
  have hfg : f.comp g = Hom.id _ _ := FreeAlgebra.hom_ext fun x ↦ by
    change f (g (FreeAlgebra.iot V₂ _ x)) = _; simp [f, g]
  have hgf : g.comp f = Hom.id _ _ := FreeAlgebra.hom_ext fun x ↦ by
    change g (f (FreeAlgebra.iot V₁ _ x)) = _; simp [f, g]
  exact ⟨⟨⟨g, f, fun x ↦ DFunLike.congr_fun hfg x, fun x ↦ DFunLike.congr_fun hgf x⟩,
    g.map_fun', fun r _ ↦ isEmptyElim r⟩⟩

private lemma cmPoset_free_cutoff_of_variety {L : Language.{0, 0}} [L.IsAlgebraic]
    {V K : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (hK : IsEquationalVariety K) (n : ℕ)
    (P : CmPoset L (FreeAlgebra V (ULift.{w} (Fin n))) → Prop)
    (hP : ∀ μ : CmPoset L (FreeAlgebra V (ULift.{w} (Fin n))),
      P μ ↔ Bundled.of (c := L.Structure) μ.1.Quotient ∈ K) :
    let V_k := V ∩ K
    let hVk := SubvarietyClass.isEquationalVariety_inter hV hK
    let q : FreeAlgebra V (ULift.{w} (Fin n)) →[L] FreeAlgebra V_k (ULift.{w} (Fin n)) :=
      FreeAlgebra.liftOfMem (Set.inter_subset_left (freeAlgebra_mem_of_variety hVk n))
        (FreeAlgebra.iot V_k _)
    ∃ e : CmPoset L (FreeAlgebra V_k (ULift.{w} (Fin n))) ≃o
        {μ : CmPoset L (FreeAlgebra V (ULift.{w} (Fin n))) // P μ},
      ∀ (ν : CmPoset L (FreeAlgebra V_k (ULift.{w} (Fin n))))
        (x y : FreeAlgebra V (ULift.{w} (Fin n))), (e ν).1.1 x y ↔ ν.1 (q x) (q y) := by
  intro V_k hVk q
  let F := FreeAlgebra V (ULift.{w} (Fin n)); let F_k := FreeAlgebra V_k (ULift.{w} (Fin n))
  have hq_surj : Function.Surjective q := fun y ↦ by
    have hle : Substructure.closure L (Set.range (FreeAlgebra.iot V_k _)) ≤ q.range :=
      Substructure.closure_le.mpr fun _ ⟨u, hu⟩ ↦
        ⟨FreeAlgebra.iot V _ u, hu ▸ FreeAlgebra.liftOfMem_iot _ _ u⟩
    exact (FreeAlgebra.closure_range_iot V_k _ ▸ hle) (Substructure.mem_top y)
  have hker_iff : ∀ μ : CmPoset L F, Congruence.ker q ≤ μ.1 ↔ P μ := fun μ ↦ by
    rw [hP μ]; refine ⟨fun hle ↦ ?_, fun hKmem ↦ ?_⟩
    · let eQ := Congruence.quotientKerEquivOfSurjective q hq_surj
      let φ := ((Congruence.ker q).lift μ.1.quotMk (hle.trans_eq μ.1.ker_quotMk.symm)).comp
        eQ.symm.toHom
      refine (isEquationalVariety_iff_closed.mp hK).1
        ⟨Bundled.of F_k, (freeAlgebra_mem_of_variety hVk n).2, φ, fun z ↦ ?_⟩
      obtain ⟨x, rfl⟩ := μ.1.quotMk_surjective z; refine ⟨q x, ?_⟩
      have he : eQ.symm (q x) = (Congruence.ker q).quotMk x :=
        eQ.symm_apply_eq.mpr (Congruence.quotientKerEquivOfSurjective_quotMk q hq_surj x).symm
      exact (congrArg ((Congruence.ker q).lift μ.1.quotMk _) he).trans
        ((Congruence.ker q).lift_quotMk μ.1.quotMk _ x)
    · have hQVk : Bundled.of (c := L.Structure) μ.1.Quotient ∈ V_k :=
        ⟨hV.quotient_mem (freeAlgebra_mem_of_variety hV n) μ.1, hKmem⟩
      let ψ := FreeAlgebra.liftOfMem hQVk (fun u ↦ μ.1.quotMk (FreeAlgebra.iot V _ u))
      have hcomp : ψ.comp q = μ.1.quotMk := FreeAlgebra.hom_ext fun u ↦ by
        change ψ (q (FreeAlgebra.iot V _ u)) = _; simp [q, ψ]
      intro x y hxy; exact Congruence.quotMk_eq_iff.mp <| by
        simpa [← hcomp] using congrArg ψ ((Congruence.ker_rel q).mp hxy)
  let eQ := cmPosetOfSurjectiveHom q hq_surj
  exact ⟨{
    toFun := fun ν ↦ ⟨(eQ ν).1, (hker_iff _).mp (eQ ν).2⟩
    invFun := fun μ ↦ eQ.symm ⟨μ.1, (hker_iff μ.1).mpr μ.2⟩
    left_inv := fun ν ↦ eQ.symm_apply_apply ν
    right_inv := fun μ ↦
      Subtype.ext (Subtype.ext (congrArg (fun x ↦ x.1.1) (eQ.apply_symm_apply ⟨μ.1, _⟩)))
    map_rel_iff' := fun {_ _} ↦ eQ.le_iff_le },
    fun ν x y ↦ cmPosetOfSurjectiveHom_rel q hq_surj ν x y⟩

private lemma cmPoset_freeHi_varHik_exists {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) (k n : ℕ)
    [Fintype (CmPoset hilbertLanguage (FreeHi V n))] :
    let V_k := V ∩ varHik.{w} k
    let hVk := SubvarietyClass.isEquationalVariety_inter hV (isEquationalVariety_varHik k)
    let q : FreeHi V n →[hilbertLanguage] FreeHi V_k n :=
      FreeAlgebra.liftOfMem (Set.inter_subset_left (freeAlgebra_mem_of_variety hVk n))
        (FreeAlgebra.iot V_k _)
    ∃ e : CmPoset hilbertLanguage (FreeHi V_k n) ≃o
        {μ : CmPoset hilbertLanguage (FreeHi V n) // Order.posetPointDepth μ ≤ k},
      ∀ (ν : CmPoset hilbertLanguage (FreeHi V_k n)) (x y : FreeHi V n),
        (e ν).1.1 x y ↔ ν.1 (q x) (q y) :=
  cmPoset_free_cutoff_of_variety hV (isEquationalVariety_varHik k) n _ fun μ ↦ by
    have _ := finite_freeAlgebra_hi hV hVsub n
    have hQ := isEquationalVariety_varHi.quotient_mem (freeAlgebra_mem_varHi hV hVsub n) μ.1
    rw [posetPointDepth_le_iff_quotient_chain_le μ k, mem_varHik_iff_cmPosetHeightLe hQ k,
      cmPosetHeightLe_def]; rfl

/-- Order isomorphism `CmPoset hilbertLanguage (FreeHi (V ∩ varHik k) n) ≃o
{μ : CmPoset hilbertLanguage (FreeHi V n) // Order.posetPointDepth μ ≤ k}`. -/
noncomputable def cmPoset_freeHi_varHik_orderIso
    {V : Set (Bundled.{w} hilbertLanguage.Structure)} (hV : IsEquationalVariety V)
    (hVsub : V ⊆ varHi.{w}) (k n : ℕ) [Fintype (CmPoset hilbertLanguage (FreeHi V n))] :
    CmPoset hilbertLanguage (FreeHi (V ∩ varHik.{w} k) n) ≃o
      {μ : CmPoset hilbertLanguage (FreeHi V n) // Order.posetPointDepth μ ≤ k} :=
  (cmPoset_freeHi_varHik_exists hV hVsub k n).choose

theorem cmPoset_freeHi_varHik_orderIso_posetPointDepth
    {V : Set (Bundled.{w} hilbertLanguage.Structure)} (hV : IsEquationalVariety V)
    (hVsub : V ⊆ varHi.{w}) (k n : ℕ) [Fintype (CmPoset hilbertLanguage (FreeHi V n))]
    [Fintype (CmPoset hilbertLanguage (FreeHi (V ∩ varHik.{w} k) n))]
    (ν : CmPoset hilbertLanguage (FreeHi (V ∩ varHik.{w} k) n)) :
    Order.posetPointDepth (cmPoset_freeHi_varHik_orderIso hV hVsub k n ν).1 =
      Order.posetPointDepth ν :=
  posetPointDepth_orderIso_upset (fun _ _ hx hxy ↦ (Order.posetPointDepth_antitone hxy).trans hx)
    (cmPoset_freeHi_varHik_orderIso hV hVsub k n) ν

theorem cmPoset_freeHi_varHik_orderIso_freeOneSetHi
    {V : Set (Bundled.{w} hilbertLanguage.Structure)} (hV : IsEquationalVariety V)
    (hVsub : V ⊆ varHi.{w}) (k n : ℕ) [Fintype (CmPoset hilbertLanguage (FreeHi V n))]
    (ν : CmPoset hilbertLanguage (FreeHi (V ∩ varHik.{w} k) n)) :
    freeOneSetHi (cmPoset_freeHi_varHik_orderIso hV hVsub k n ν).1.1 = freeOneSetHi ν.1 := by
  let hVk := SubvarietyClass.isEquationalVariety_inter hV (isEquationalVariety_varHik k)
  let q := FreeAlgebra.liftOfMem (Set.inter_subset_left (freeAlgebra_mem_of_variety hVk n))
    (FreeAlgebra.iot (V ∩ varHik.{w} k) _)
  ext i
  have hrel := (cmPoset_freeHi_varHik_exists hV hVsub k n).choose_spec ν
    (oneVal hilbertOneTerm (FreeHi V n)) (FreeAlgebra.iot V _ (ULift.up i))
  rw [mem_freeOneSetHi_iff, mem_freeOneSetHi_iff]
  change (cmPoset_freeHi_varHik_orderIso hV hVsub k n ν).1.1 _ _ ↔ ν.1 (q _) (q _) at hrel
  rwa [HomClass.map_oneVal q hilbertOneTerm, FreeAlgebra.liftOfMem_iot] at hrel

/-- **Theorem `thm:free-Hik` (`Hi` case)**: for `V ⊆ varHi`, `V_k = V ∩ varHik k`, and `n ≥ 1`.
-/
theorem thm_free_Hik_hi {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let V_k := V ∩ varHik.{w} k
    let hVk := SubvarietyClass.isEquationalVariety_inter hV (isEquationalVariety_varHik k)
    let hVk_sub : V_k ⊆ varHi.{w} := Set.inter_subset_left.trans hVsub
    let _ := finite_freeAlgebra_hi hV hVsub n
    let _ := finite_freeAlgebra_hi hVk hVk_sub n
    let _ := fintypeCmPoset (L := hilbertLanguage) (M := FreeHi V n)
    let _ := fintypeCmPoset (L := hilbertLanguage) (M := FreeHi V_k n)
    let _ := acHilbertStr (CmPoset hilbertLanguage (FreeHi V_k n))
    Nonempty (CmPoset hilbertLanguage (FreeHi V_k n) ≃o
      {μ : CmPoset hilbertLanguage (FreeHi V n) // Order.posetPointDepth μ ≤ k}) ∧
    Nonempty (FreeHi V_k n ≃[hilbertLanguage] freeHiRepSubalgebra hVk hVk_sub hn) ∧
    (Order.posetDepth (CmPoset hilbertLanguage (FreeHi V_k n)) ≤ k ∧
      ∀ r : ℕ, k < r → Order.depthLayer (CmPoset hilbertLanguage (FreeHi V_k n)) r = ∅) ∧
    (∀ G : UpperSet (CmPoset hilbertLanguage (FreeHi V_k n)),
      ((G : Set _) ∩ Order.depthLayer (CmPoset hilbertLanguage (FreeHi V_k n)) k).Nonempty →
      let γ := ⨅ μ ∈ (G : Set (CmPoset hilbertLanguage (FreeHi V_k n))), μ.1
      let _ := quotHilbertAlgebra (freeAlgebra_mem_varHi hVk hVk_sub n) γ
      let _ := hilbertStructure (Masting γ.Quotient)
      Bundled.of (c := hilbertLanguage.Structure) (Masting γ.Quotient) ∉ V_k) ∧
    (n ≤ k → Nonempty (FreeHi V_k n ≃[hilbertLanguage] FreeHi V n)) := by
  intro V_k hVk hVk_sub _ _ ftV ftVk _; let _ := ftVk
  have hFV_k := freeAlgebra_mem_of_variety hVk n
  have hdepth : Order.posetDepth (CmPoset hilbertLanguage (FreeHi V_k n)) ≤ k :=
    (@cmPosetHeightLe_iff_posetDepth_le (FreeHi V_k n) _ ftVk k).mp
      ((mem_varHik_iff_cmPosetHeightLe (hVk_sub hFV_k) k).mp hFV_k.2)
  refine ⟨⟨cmPoset_freeHi_varHik_orderIso hV hVsub k n⟩, ⟨thm_free_hilbert_alg hVk hVk_sub hn⟩,
    ⟨hdepth, fun r hr ↦ Set.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦
      hr.not_ge ((Order.mem_depthLayer_iff.mp hμ).symm.trans_le
        ((Order.posetPointDepth_le_posetDepth μ).trans hdepth))⟩,
    fun G hGne hmem ↦ @mastingQuot_not_mem_varHik_of_layer _ (hVk_sub hFV_k) ftVk k G hGne hmem.2,
    fun hnk ↦ ?_⟩
  obtain ⟨_, hdepthV, _⟩ := lem_layers_gen_hi hV hVsub n
  exact freeAlgebra_sub_equiv hV hVk Set.inter_subset_left n ⟨freeAlgebra_mem_of_variety hV n,
    (mem_varHik_iff_cmPosetHeightLe (freeAlgebra_mem_varHi hV hVsub n) k).mpr
      ((@cmPosetHeightLe_iff_posetDepth_le (FreeHi V n) _ ftV k).mpr (hdepthV.trans hnk))⟩

private lemma cmPoset_freeHo_varHok_exists {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) (k n : ℕ)
    [Fintype (CmPoset hilbertZeroLanguage (FreeHo V₀ n))] :
    let V₀_k := V₀ ∩ varHok.{w} k
    let hV0k := SubvarietyClass.isEquationalVariety_inter hV₀ (isEquationalVariety_varHok k)
    let q : FreeHo V₀ n →[hilbertZeroLanguage] FreeHo V₀_k n :=
      FreeAlgebra.liftOfMem (Set.inter_subset_left (freeAlgebra_mem_of_variety hV0k n))
        (FreeAlgebra.iot V₀_k _)
    ∃ e : CmPoset hilbertZeroLanguage (FreeHo V₀_k n) ≃o
        {μ : CmPoset hilbertZeroLanguage (FreeHo V₀ n) // Order.posetPointDepth μ ≤ k},
      ∀ (ν : CmPoset hilbertZeroLanguage (FreeHo V₀_k n)) (x y : FreeHo V₀ n),
        (e ν).1.1 x y ↔ ν.1 (q x) (q y) :=
  cmPoset_free_cutoff_of_variety hV₀ (isEquationalVariety_varHok k) n _ fun μ ↦ by
    have _ := finite_freeAlgebra_ho hV₀ hV₀sub n
    have hQ := isEquationalVariety_varHo.quotient_mem (freeAlgebra_mem_varHo hV₀ hV₀sub n) μ.1
    rw [posetPointDepth_le_iff_quotient_chain_le μ k, mem_varHok_iff_chain_le hQ k]; rfl

/-- Order isomorphism `CmPoset hilbertZeroLanguage (FreeHo (V₀ ∩ varHok k) n) ≃o
{μ : CmPoset hilbertZeroLanguage (FreeHo V₀ n) // Order.posetPointDepth μ ≤ k}`. -/
noncomputable def cmPoset_freeHo_varHok_orderIso
    {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)} (hV₀ : IsEquationalVariety V₀)
    (hV₀sub : V₀ ⊆ varHo.{w}) (k n : ℕ) [Fintype (CmPoset hilbertZeroLanguage (FreeHo V₀ n))] :
    CmPoset hilbertZeroLanguage (FreeHo (V₀ ∩ varHok.{w} k) n) ≃o
      {μ : CmPoset hilbertZeroLanguage (FreeHo V₀ n) // Order.posetPointDepth μ ≤ k} :=
  (cmPoset_freeHo_varHok_exists hV₀ hV₀sub k n).choose

theorem cmPoset_freeHo_varHok_orderIso_posetPointDepth
    {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)} (hV₀ : IsEquationalVariety V₀)
    (hV₀sub : V₀ ⊆ varHo.{w}) (k n : ℕ) [Fintype (CmPoset hilbertZeroLanguage (FreeHo V₀ n))]
    [Fintype (CmPoset hilbertZeroLanguage (FreeHo (V₀ ∩ varHok.{w} k) n))]
    (ν : CmPoset hilbertZeroLanguage (FreeHo (V₀ ∩ varHok.{w} k) n)) :
    Order.posetPointDepth (cmPoset_freeHo_varHok_orderIso hV₀ hV₀sub k n ν).1 =
      Order.posetPointDepth ν :=
  posetPointDepth_orderIso_upset (fun _ _ hx hxy ↦ (Order.posetPointDepth_antitone hxy).trans hx)
    (cmPoset_freeHo_varHok_orderIso hV₀ hV₀sub k n) ν

theorem cmPoset_freeHo_varHok_orderIso_freeOneSetHo
    {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)} (hV₀ : IsEquationalVariety V₀)
    (hV₀sub : V₀ ⊆ varHo.{w}) (k n : ℕ) [Fintype (CmPoset hilbertZeroLanguage (FreeHo V₀ n))]
    (ν : CmPoset hilbertZeroLanguage (FreeHo (V₀ ∩ varHok.{w} k) n)) :
    freeOneSetHo (cmPoset_freeHo_varHok_orderIso hV₀ hV₀sub k n ν).1.1 = freeOneSetHo ν.1 := by
  let hV0k := SubvarietyClass.isEquationalVariety_inter hV₀ (isEquationalVariety_varHok k)
  let q := FreeAlgebra.liftOfMem (Set.inter_subset_left (freeAlgebra_mem_of_variety hV0k n))
    (FreeAlgebra.iot (V₀ ∩ varHok.{w} k) _)
  ext i
  have hrel := (cmPoset_freeHo_varHok_exists hV₀ hV₀sub k n).choose_spec ν
    (oneVal hilbertZeroOneTerm (FreeHo V₀ n)) (FreeAlgebra.iot V₀ _ (ULift.up i))
  rw [mem_freeOneSetHo_iff, mem_freeOneSetHo_iff]
  change (cmPoset_freeHo_varHok_orderIso hV₀ hV₀sub k n ν).1.1 _ _ ↔ ν.1 (q _) (q _) at hrel
  rwa [HomClass.map_oneVal q hilbertZeroOneTerm, FreeAlgebra.liftOfMem_iot] at hrel

/-- **Theorem `thm:free-Hik` (`Ho` case)**: for `V₀ ⊆ varHo`, `V₀_k = V₀ ∩ varHok k`, and
`n ≥ 1`. -/
theorem thm_free_Hik_ho {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let V₀_k := V₀ ∩ varHok.{w} k
    let hV0k := SubvarietyClass.isEquationalVariety_inter hV₀ (isEquationalVariety_varHok k)
    let hV0k_sub : V₀_k ⊆ varHo.{w} := Set.inter_subset_left.trans hV₀sub
    let _ := finite_freeAlgebra_ho hV₀ hV₀sub n
    let _ := finite_freeAlgebra_ho hV0k hV0k_sub n
    let _ := fintypeCmPoset (L := hilbertZeroLanguage) (M := FreeHo V₀ n)
    let _ := fintypeCmPoset (L := hilbertZeroLanguage) (M := FreeHo V₀_k n)
    let _ := acHilbertZeroStr (CmPoset hilbertZeroLanguage (FreeHo V₀_k n))
    Nonempty (CmPoset hilbertZeroLanguage (FreeHo V₀_k n) ≃o
      {μ : CmPoset hilbertZeroLanguage (FreeHo V₀ n) // Order.posetPointDepth μ ≤ k}) ∧
    Nonempty (FreeHo V₀_k n ≃[hilbertZeroLanguage] freeHoRepSubalgebra hV0k hV0k_sub hn) ∧
    (Order.posetDepth (CmPoset hilbertZeroLanguage (FreeHo V₀_k n)) ≤ k ∧
      ∀ r : ℕ, k < r → Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo V₀_k n)) r = ∅) ∧
    (∀ G : UpperSet (CmPoset hilbertZeroLanguage (FreeHo V₀_k n)),
      ((G : Set _) ∩ Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo V₀_k n)) k).Nonempty →
      let γ := ⨅ μ ∈ (G : Set (CmPoset hilbertZeroLanguage (FreeHo V₀_k n))), μ.1
      let _ := quotHilbertZeroAlgebra (freeAlgebra_mem_varHo hV0k hV0k_sub n) γ
      let _ := quotHilbertZeroBot γ
      let _ := mastingBot (A := γ.Quotient)
      let _ := hilbertZeroStructure (Masting γ.Quotient)
      Bundled.of (c := hilbertZeroLanguage.Structure) (Masting γ.Quotient) ∉ V₀_k) ∧
    (n + 1 ≤ k → Nonempty (FreeHo V₀_k n ≃[hilbertZeroLanguage] FreeHo V₀ n)) := by
  intro V₀_k hV0k hV0k_sub _ _ ftV ftVk _; let _ := ftVk
  have hFV_k := freeAlgebra_mem_of_variety hV0k n
  have hdepth : Order.posetDepth (CmPoset hilbertZeroLanguage (FreeHo V₀_k n)) ≤ k :=
    (@mem_varHok_iff_posetDepth_le (Bundled.of (FreeHo V₀_k n))
      (hV0k_sub hFV_k) ftVk k).mp hFV_k.2
  refine ⟨⟨cmPoset_freeHo_varHok_orderIso hV₀ hV₀sub k n⟩, ⟨thm_free_hi0_alg hV0k hV0k_sub hn⟩,
    ⟨hdepth, fun r hr ↦ Set.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦
      hr.not_ge ((Order.mem_depthLayer_iff.mp hμ).symm.trans_le
        ((Order.posetPointDepth_le_posetDepth μ).trans hdepth))⟩,
    fun G hGne hmem ↦
      @mastingQuot_not_mem_varHok_of_layer _ (hV0k_sub hFV_k) ftVk k G hGne hmem.2,
    fun hnk ↦ ?_⟩
  obtain ⟨_, hdepthV, _⟩ := lem_layers_gen_ho hV₀ hV₀sub n
  exact freeAlgebra_sub_equiv hV₀ hV0k Set.inter_subset_left n ⟨freeAlgebra_mem_of_variety hV₀ n,
    (@mem_varHok_iff_posetDepth_le (Bundled.of (FreeHo V₀ n))
      (freeAlgebra_mem_varHo hV₀ hV₀sub n) ftV k).mpr (hdepthV.trans hnk)⟩

end MastingWithBotAndFreeHik

/-! ### 3. Repaired `thm:free-Brk` (`H_k` vs. `B_k`) -/

section FreeBrk

/-- **Formalization note (`thm:free-Brk`)**: the printed statement replaces `(H_k)` with `(B_k)`,
which fails at `W = varBr`, `n = 4`, `k = 4` (`not_free_varBr_equiv_mod_Bk_4`). The repaired
theorems `thm_free_Brk_br` and `thm_free_Brk_bo` use `varBrHk k` and `varBoHk k`. -/
theorem not_free_varBr_equiv_mod_Bk_note :
    ¬ Nonempty (FreeBr varBr.{w} 4 ≃[brouwerianLanguage] FreeBr (varBrBk.{w} 4) 4) := by
  rw [varBrBk_def, boundedWidthEqBr_def]; exact not_free_varBr_equiv_mod_Bk_4.{w, w}

private def cmPosetFreeAlgebraCastLocal {L : Language.{0, 0}}
    {V₁ V₂ : Set (Bundled.{w} L.Structure)} (h : V₁ = V₂) (X : Type w) :
    CmPoset L (FreeAlgebra V₁ X) ≃o CmPoset L (FreeAlgebra V₂ X) := by
  subst h; exact OrderIso.refl _

private def restrictOrderIsoDepth {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (e : P ≃o Q) (k : ℕ) :
    {x : P // Order.posetPointDepth x ≤ k} ≃o {y : Q // Order.posetPointDepth y ≤ k} where
  toFun x := ⟨e x.1, (orderIso_posetPointDepth e x.1).symm ▸ x.2⟩
  invFun y := ⟨e.symm y.1, (orderIso_posetPointDepth e.symm y.1).symm ▸ y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' {_ _} := e.le_iff_le

private def localBoConToBr (B : Type w) [brouwerianZeroLanguage.Structure B] :
    brouwerianZeroLanguage.Congruence B ≃o
      @Congruence brouwerianLanguage B (brouwerianZeroToBrouwerianStr B) :=
  let _ := brouwerianZeroToBrouwerianStr B
  { toFun := fun c ↦ ⟨c.toSetoid, fun {n} f {_ _} h ↦ match n, f with
      | 0, .one => c.fun_equiv (f := BrouwerianZeroOp.one) h
      | 2, .inf => c.fun_equiv (f := BrouwerianZeroOp.inf) h
      | 2, .imp => c.fun_equiv (f := BrouwerianZeroOp.imp) h⟩
    invFun := fun c ↦ ⟨c.toSetoid, fun {n} f {x y} h ↦ match n, f with
      | 0, .one => c.fun_equiv (f := BrouwerianOp.one) h
      | 0, .zero => Subsingleton.elim x y ▸ c.refl _
      | 2, .inf => c.fun_equiv (f := BrouwerianOp.inf) h
      | 2, .imp => c.fun_equiv (f := BrouwerianOp.imp) h⟩
    left_inv := fun _ ↦ Congruence.ext fun _ _ ↦ Iff.rfl
    right_inv := fun _ ↦ Congruence.ext fun _ _ ↦ Iff.rfl, map_rel_iff' := Iff.rfl }

private lemma mem_varBoHk_iff_chain_le {B : Bundled.{w} brouwerianZeroLanguage.Structure}
    (hB : B ∈ varBo.{w}) (k : ℕ) :
    B ∈ varBoHk.{w} k ↔
      ∀ (m : ℕ) (f : Fin m → CmPoset brouwerianZeroLanguage B), StrictMono f → m ≤ k := by
  have hBred := mem_varBr_brouwerianZeroToBrouwerian hB
  rw [mem_varBoHk_iff, and_iff_right hB,
    mem_varHik_iff_cmPosetHeightLe (mem_varHi_brouwerianToHilbert hBred) k,
    cmPosetHeightLe_brouwerianToHilbert_iff hBred k]
  let _ := brouwerianZeroToBrouwerianStr B; let e := cmPosetOfCongrIso (localBoConToBr B)
  exact ⟨fun h m f hf ↦ h m (e ∘ f) (e.strictMono.comp hf),
    fun h m f hf ↦ h m (e.symm ∘ f) (e.symm.strictMono.comp hf)⟩

/-- **Theorem `thm:free-Brk` (`Br` case, repaired with `(H_k)`)**: for
`W : SubvarietyClass varBr`, `W_k = W ∩ varBrHk k`, and `n ≥ 1`. -/
theorem thm_free_Brk_br (W : SubvarietyClass varBr.{w}) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let W_k : SubvarietyClass varBr.{w} :=
      ⟨(W : Set _) ∩ varBrHk.{w} k,
        SubvarietyClass.isEquationalVariety_inter W.isVariety (isEquationalVariety_varBrHk k),
        Set.inter_subset_left.trans W.subset⟩
    let V_k : Set (Bundled.{w} hilbertLanguage.Structure) := (subvarietyEmbedBrHi W_k : Set _)
    let _ := finite_freeAlgebra_br W.isVariety W.subset n
    let _ := finite_freeAlgebra_br W_k.isVariety W_k.subset n
    let _ := fintypeCmPoset (L := brouwerianLanguage) (M := FreeBr W n)
    let _ := fintypeCmPoset (L := brouwerianLanguage) (M := FreeBr W_k n)
    let _ := acBrouwerianStr (CmPoset hilbertLanguage (FreeHi V_k n))
    Nonempty (CmPoset brouwerianLanguage (FreeBr W_k n) ≃o
      {μ : CmPoset brouwerianLanguage (FreeBr W n) // Order.posetPointDepth μ ≤ k}) ∧
    (Nonempty (FreeBr W_k n ≃[brouwerianLanguage]
        AcAlg (CmPoset hilbertLanguage (FreeHi V_k n))) ∧
      Substructure.closure brouwerianLanguage (⋃ i : Fin n,
        {C : AcAlg (CmPoset hilbertLanguage (FreeHi V_k n)) |
          (C : Set _) ⊆ cmMapSSet hilbertLanguage hilbertOneTerm
            (FreeAlgebra.iot V_k _ (ULift.up i))}) = ⊤) ∧
    (Order.posetDepth (CmPoset brouwerianLanguage (FreeBr W_k n)) ≤ k ∧
      ∀ r : ℕ, k < r → Order.depthLayer (CmPoset brouwerianLanguage (FreeBr W_k n)) r = ∅) ∧
    (n ≤ k → Nonempty (FreeBr W_k n ≃[brouwerianLanguage] FreeBr W n)) := by
  intro W_k V_k _ _ ftW ftWk _
  let V : Set (Bundled.{w} hilbertLanguage.Structure) := (subvarietyEmbedBrHi W : Set _)
  have _ := finite_freeAlgebra_hi
    (subvarietyEmbedBrHi W).isVariety (subvarietyEmbedBrHi W).subset n
  let ftHV := fintypeCmPoset (L := hilbertLanguage) (M := FreeHi V n)
  let ⟨eWk⟩ := (thm_same_con W_k n).2.2; let ⟨eW⟩ := (thm_same_con W n).2.2
  have hFW_k := freeAlgebra_mem_of_variety W_k.isVariety n
  have hdepth : Order.posetDepth (CmPoset brouwerianLanguage (FreeBr W_k n)) ≤ k :=
    (@posetDepth_le_iff_chain_le _ _ ftWk k).mpr <|
      (cmPosetHeightLe_brouwerianToHilbert_iff (W_k.subset hFW_k) k).mp <|
        (mem_varBrHk_iff_cmPosetHeightLe (W_k.subset hFW_k) k).mp hFW_k.2
  refine ⟨⟨((eWk.trans (cmPosetFreeAlgebraCastLocal
        (subvarietyEmbedBrHi_inter_varBrHk W k) _)).trans
      (@cmPoset_freeHi_varHik_orderIso V (subvarietyEmbedBrHi W).isVariety
        (subvarietyEmbedBrHi W).subset k n ftHV)).trans
      (@restrictOrderIsoDepth _ _ _ _ ftHV ftW eW.symm k)⟩,
    thm_free_br_semi W_k hn,
    ⟨hdepth, fun r hr ↦ Set.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦
      hr.not_ge ((Order.mem_depthLayer_iff.mp hμ).symm.trans_le
        ((@Order.posetPointDepth_le_posetDepth _ _ ftWk μ).trans hdepth))⟩,
    fun hnk ↦ ?_⟩
  have hFW := freeAlgebra_mem_of_variety W.isVariety n
  refine freeAlgebra_sub_equiv W.isVariety W_k.isVariety Set.inter_subset_left n ⟨hFW,
    (mem_varBrHk_iff_cmPosetHeightLe (W.subset hFW) k).mpr <|
      (cmPosetHeightLe_brouwerianToHilbert_iff (W.subset hFW) k).mpr fun m f hf ↦ ?_⟩
  obtain ⟨_, hdepthV, _⟩ := @lem_layers_gen_hi V (subvarietyEmbedBrHi W).isVariety
    (subvarietyEmbedBrHi W).subset n ftHV
  exact ((@posetDepth_le_iff_chain_le _ _ ftHV n).mp hdepthV m (eW ∘ f)
    (eW.strictMono.comp hf)).trans hnk

/-- **Theorem `thm:free-Brk` (`Bo` case, repaired with `(H_k)`)**: for
`W₀ : SubvarietyClass varBo`, `W₀_k = W₀ ∩ varBoHk k`, and `n ≥ 1`. -/
theorem thm_free_Brk_bo (W₀ : SubvarietyClass varBo.{w}) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let W₀_k : SubvarietyClass varBo.{w} :=
      ⟨(W₀ : Set _) ∩ varBoHk.{w} k,
        SubvarietyClass.isEquationalVariety_inter W₀.isVariety (isEquationalVariety_varBoHk k),
        Set.inter_subset_left.trans W₀.subset⟩
    let V₀_k : Set (Bundled.{w} hilbertZeroLanguage.Structure) :=
      (subvarietyEmbedBoHo W₀_k : Set _)
    let _ := finite_freeAlgebra_bo W₀.isVariety W₀.subset n
    let _ := finite_freeAlgebra_bo W₀_k.isVariety W₀_k.subset n
    let _ := fintypeCmPoset (L := brouwerianZeroLanguage) (M := FreeBo W₀ n)
    let _ := fintypeCmPoset (L := brouwerianZeroLanguage) (M := FreeBo W₀_k n)
    let _ := acBrouwerianZeroStr (CmPoset hilbertZeroLanguage (FreeHo V₀_k n))
    let _ : Finite (CmPoset hilbertZeroLanguage (FreeHo V₀_k n)) :=
      @cmPoset_finite_of_finite hilbertZeroLanguage (FreeHo V₀_k n) _
        (finite_freeAlgebra_ho (V₀ := V₀_k) (subvarietyEmbedBoHo W₀_k).isVariety
          (subvarietyEmbedBoHo W₀_k).subset n)
    let _ := Fintype.ofFinite (CmPoset hilbertZeroLanguage (FreeHo V₀_k n))
    Nonempty (CmPoset brouwerianZeroLanguage (FreeBo W₀_k n) ≃o
      {μ : CmPoset brouwerianZeroLanguage (FreeBo W₀ n) // Order.posetPointDepth μ ≤ k}) ∧
    (Nonempty (FreeBo W₀_k n ≃[brouwerianZeroLanguage]
        AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀_k n))) ∧
      Substructure.closure brouwerianZeroLanguage
        ((⋃ i : Fin n, {C : AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀_k n)) |
          (C : Set _) ⊆ cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm
            (FreeAlgebra.iot V₀_k _ (ULift.up i))}) ∪
        {C : AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀_k n)) |
          (C : Set _) ⊆ Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo V₀_k n)) 1}) =
        ⊤) ∧
    (Order.posetDepth (CmPoset brouwerianZeroLanguage (FreeBo W₀_k n)) ≤ k ∧
      ∀ r : ℕ, k < r → Order.depthLayer (CmPoset brouwerianZeroLanguage (FreeBo W₀_k n)) r = ∅) ∧
    (n + 1 ≤ k → Nonempty (FreeBo W₀_k n ≃[brouwerianZeroLanguage] FreeBo W₀ n)) := by
  intro W₀_k V₀_k _ _ ftW ftWk _ _ _
  let V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure) := (subvarietyEmbedBoHo W₀ : Set _)
  have _ := finite_freeAlgebra_ho (subvarietyEmbedBoHo W₀).isVariety
    (subvarietyEmbedBoHo W₀).subset n
  let ftHV := fintypeCmPoset (L := hilbertZeroLanguage) (M := FreeHo V₀ n)
  let ⟨eWk⟩ := (thm_same_con_zero W₀_k n).2.2; let ⟨eW⟩ := (thm_same_con_zero W₀ n).2.2
  have hFW_k := freeAlgebra_mem_of_variety W₀_k.isVariety n
  have hdepth : Order.posetDepth (CmPoset brouwerianZeroLanguage (FreeBo W₀_k n)) ≤ k :=
    (@posetDepth_le_iff_chain_le _ _ ftWk k).mpr <|
      (mem_varBoHk_iff_chain_le (W₀_k.subset hFW_k) k).mp hFW_k.2
  refine ⟨⟨((eWk.trans (cmPosetFreeAlgebraCastLocal
        (subvarietyEmbedBoHo_inter_varBoHk W₀ k) _)).trans
      (@cmPoset_freeHo_varHok_orderIso V₀ (subvarietyEmbedBoHo W₀).isVariety
        (subvarietyEmbedBoHo W₀).subset k n ftHV)).trans
      (@restrictOrderIsoDepth _ _ _ _ ftHV ftW eW.symm k)⟩,
    thm_free_br_semi_0 W₀_k hn,
    ⟨hdepth, fun r hr ↦ Set.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦
      hr.not_ge ((Order.mem_depthLayer_iff.mp hμ).symm.trans_le
        ((@Order.posetPointDepth_le_posetDepth _ _ ftWk μ).trans hdepth))⟩,
    fun hnk ↦ ?_⟩
  have hFW := freeAlgebra_mem_of_variety W₀.isVariety n
  refine freeAlgebra_sub_equiv W₀.isVariety W₀_k.isVariety Set.inter_subset_left n ⟨hFW,
    (mem_varBoHk_iff_chain_le (W₀.subset hFW) k).mpr fun m f hf ↦ ?_⟩
  obtain ⟨_, hdepthV, _⟩ := @lem_layers_gen_ho V₀ (subvarietyEmbedBoHo W₀).isVariety
    (subvarietyEmbedBoHo W₀).subset n ftHV
  exact ((@posetDepth_le_iff_chain_le _ _ ftHV (n + 1)).mp hdepthV m (eW ∘ f)
    (eW.strictMono.comp hf)).trans hnk

end FreeBrk

end Papers.arxiv_2607_18852
