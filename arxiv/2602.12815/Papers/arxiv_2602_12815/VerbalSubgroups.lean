module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shrinit Singh, "Subgroup measures and
   profinite rigidity in free groups", arXiv:2602.12815 (v2), https://arxiv.org/abs/2602.12815v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Automorphism.AbelianizationSurj
public import PaperLib.GroupTheory.FiniteAbelian.LatticeInvariantFactors
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Papers.arxiv_2602_12815.SetwiseVsMarked

import PaperLib.GroupTheory.FreeGroup.HallSeparability
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.Group.OpenNormalSubgroup
import TauCeti.Topology.Algebra.Group.Profinite.Basic
import TauCeti.Topology.Algebra.Group.Profinite.Completion
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Automatic Finite Index, Verbal Subgroups, and Measure Detection

Formalization of `arXiv:2602.12815v2` (Shrinit Singh), Section 4.1 (`sec:verbal`):
automatic finite index (`lem:normal-fi` / `finiteIndex_of_fg_of_normal`, `prop:fi-automatic`,
`rmk:fi-automatic`), finite-index verbal and profinitely characteristic examples (`ex:verbal`),
and measure detection (`thm:measure-detected`). Uses only standard Lean axioms.
-/

public section

open scoped Pointwise commutatorElement

universe u

namespace Papers.arxiv_2602_12815

open CategoryTheory

private abbrev Comp (G : Type u) [Group G] :=
  ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)

private abbrev etaH (G : Type u) [Group G] : G →* Comp G :=
  (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom

private abbrev etaF (G : Type u) [Group G] : G → Comp G :=
  ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G)

/-! ### Shared Helpers and Abelianization Submodule API -/

private noncomputable def completionAut {G : Type u} [Group G] (φ : MulAut G) :
    Comp G ≃ₜ* Comp G := by
  let eqG := TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv G (Comp G)
  let fwd := eqG.symm ((etaH G).comp φ.toMonoidHom)
  let bwd := eqG.symm ((etaH G).comp φ.symm.toMonoidHom)
  have hext : ∀ (ψ₁ ψ₂ : MulAut G), ψ₂.symm = ψ₁ →
      (eqG.symm ((etaH G).comp ψ₁.toMonoidHom)).comp
        (eqG.symm ((etaH G).comp ψ₂.toMonoidHom)) = ContinuousMonoidHom.id _ :=
    fun ψ₁ ψ₂ h ↦ TauCeti.ProfiniteCompletion.continuousMonoidHom_ext G fun x ↦ by
      change (eqG.symm ((etaH G).comp ψ₁.toMonoidHom))
        ((eqG.symm ((etaH G).comp ψ₂.toMonoidHom)) (etaF G x)) = etaF G x
      rw [TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn]
      change (eqG.symm ((etaH G).comp ψ₁.toMonoidHom)) (etaF G (ψ₂ x)) = etaF G x
      rw [TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn]
      change etaF G (ψ₁ (ψ₂ x)) = etaF G x; subst h; rw [ψ₂.symm_apply_apply]
  have hbf := hext φ.symm φ rfl; have hfb := hext φ φ.symm (by simp)
  exact ContinuousMulEquiv.mk
    ⟨⟨fwd, bwd, fun x ↦ DFunLike.congr_fun hbf x, fun x ↦ DFunLike.congr_fun hfb x⟩,
      fwd.map_mul'⟩ fwd.continuous bwd.continuous

/-- If a continuous automorphism `Θ` of the profinite completion agrees on `H` with `α : H ≃* L`,
then `Θ` carries the profinite closure of `H` onto that of `L`. -/
theorem completionClosure_eq_map_of_hΘ {G : Type u} [Group G] {H L : Subgroup G}
    (α : H ≃* L)
    (Θ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G))
    (hΘ : ∀ h : H, Θ (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) h.1) =
      ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) (α h).1) :
    (completionClosure L).toSubgroup =
      (completionClosure H).toSubgroup.map Θ.toMulEquiv.toMonoidHom := by
  have hmap : L.map (etaH G) = (H.map (etaH G)).map Θ.toMulEquiv.toMonoidHom := by
    ext y; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]; constructor
    · rintro ⟨x, hx, rfl⟩; obtain ⟨h, hh⟩ := α.surjective ⟨x, hx⟩
      refine ⟨etaF G h.1, ⟨h.1, h.2, rfl⟩, ?_⟩
      change Θ (etaF G h.1) = etaF G x; rw [hΘ h, hh]
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩; exact ⟨(α ⟨h, hh⟩).1, (α ⟨h, hh⟩).2, (hΘ ⟨h, hh⟩).symm⟩
  rw [completionClosure_toSubgroup, completionClosure_toSubgroup, hmap]
  apply SetLike.coe_injective; rw [Subgroup.topologicalClosure_coe, Subgroup.coe_map]
  change closure (Θ.toHomeomorph '' (H.map (etaH G) : Set (Comp G))) =
    Θ.toHomeomorph '' ((H.map (etaH G)).topologicalClosure : Set (Comp G))
  rw [Subgroup.topologicalClosure_coe]; exact (Θ.toHomeomorph.image_closure _).symm

private lemma completionClosure_map_aut {G : Type u} [Group G] (H : Subgroup G) (φ : MulAut G) :
    (completionClosure (H.map φ.toMonoidHom)).toSubgroup =
      (completionClosure H).toSubgroup.map (completionAut φ).toMulEquiv.toMonoidHom :=
  completionClosure_eq_map_of_hΘ (MulEquiv.subgroupMap φ H) (completionAut φ) fun h ↦
    TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn G (Comp G)
      ((etaH G).comp φ.toMonoidHom) h.1

/-- Every finite-index subgroup of `FreeGroup (Fin n)` is finitely generated (Schreier). -/
theorem subgroup_fg_of_finiteIndex {n : ℕ} (H : Subgroup (FreeGroup (Fin n)))
    [H.FiniteIndex] : H.FG :=
  (Group.fg_iff_subgroup_fg H).mp (Subgroup.fg_of_index_ne_zero H)

/-- Finite generation transfers along a group isomorphism between subgroups. -/
theorem fg_of_mulEquiv {n : ℕ} {H L : Subgroup (FreeGroup (Fin n))} (hH : H.FG)
    (α : H ≃* L) : L.FG :=
  (Group.fg_iff_subgroup_fg L).mp (Group.fg_of_surjective (f := α.toMonoidHom) α.surjective)

/-- The image of a finitely generated subgroup under an automorphism is finitely generated. -/
theorem fg_map_aut {n : ℕ} {H : Subgroup (FreeGroup (Fin n))} (hH : H.FG)
    (φ : MulAut (FreeGroup (Fin n))) : (H.map φ.toMonoidHom).FG :=
  fg_of_mulEquiv hH (MulEquiv.subgroupMap φ H)

private lemma finiteIndex_completionClosure {G : Type u} [Group G] (K : Subgroup G)
    [K.FiniteIndex] : (completionClosure K).toSubgroup.FiniteIndex := by
  let H := (completionClosure K).toSubgroup
  have : Finite (G ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  let f : G ⧸ K → Comp G ⧸ H := fun c ↦ QuotientGroup.mk (etaF G (Quotient.out c))
  suffices hsurj : Function.Surjective f from
    @Subgroup.finiteIndex_of_finite_quotient _ _ H (Finite.of_surjective f hsurj)
  let S : Set (Comp G) :=
    ⋃ c : G ⧸ K, (fun z ↦ etaF G (Quotient.out c) * z) '' (H : Set (Comp G))
  have hS_closed : IsClosed S := isClosed_iUnion_of_finite fun c ↦ by
    have hpre : ((fun z ↦ etaF G (Quotient.out c) * z) '' (H : Set (Comp G))) =
        (fun z : Comp G ↦ (etaF G (Quotient.out c))⁻¹ * z) ⁻¹' (H : Set (Comp G)) := by
      ext z; simp only [Set.mem_image, Set.mem_preimage, SetLike.mem_coe]
      exact ⟨fun ⟨w, hw, hzw⟩ ↦ by rw [← hzw]; simpa [← mul_assoc] using hw,
        fun hz ↦ ⟨_, hz, by group⟩⟩
    rw [hpre]; exact (completionClosure K).isClosed'.preimage (continuous_const_mul _)
  have hS_univ : S = Set.univ := by
    rw [← Set.univ_subset_iff,
      ← (ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of G)).closure_range]
    refine closure_minimal ?_ hS_closed
    rintro _ ⟨g, rfl⟩; refine Set.mem_iUnion.mpr ⟨(QuotientGroup.mk g : G ⧸ K), ?_⟩
    have hmem : (Quotient.out (QuotientGroup.mk g : G ⧸ K))⁻¹ * g ∈ K := by
      rw [← QuotientGroup.leftRel_apply]
      exact Quotient.exact (Quotient.out_eq (QuotientGroup.mk g : G ⧸ K))
    refine ⟨etaF G ((Quotient.out (QuotientGroup.mk g : G ⧸ K))⁻¹ * g), ?_, ?_⟩
    · dsimp [H]; rw [completionClosure_toSubgroup]
      exact Subgroup.le_topologicalClosure _ ⟨_, hmem, rfl⟩
    · change etaH G _ * etaH G _ = etaH G g; rw [← map_mul, mul_inv_cancel_left]
  intro q; obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨c, w, hw, hzw⟩ := Set.mem_iUnion.mp (hS_univ ▸ Set.mem_univ z)
  refine ⟨c, ?_⟩; change QuotientGroup.mk (etaF G (Quotient.out c)) = QuotientGroup.mk z
  rw [QuotientGroup.eq]
  exact (show (etaF G (Quotient.out c))⁻¹ * z = w by rw [← hzw]; group) ▸ hw

/-- The profinite closure of a finite-index subgroup is open in the profinite completion. -/
theorem isOpen_completionClosure {G : Type u} [Group G] (K : Subgroup G) [K.FiniteIndex] :
    IsOpen ((completionClosure K).toSubgroup :
      Set (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G))) := by
  have : (completionClosure K).toSubgroup.FiniteIndex := finiteIndex_completionClosure K
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (completionClosure K).isClosed'

/-- The commutator subgroup `[G, G]` is the verbal subgroup of the commutator word. -/
theorem commutator_eq_verbalSubgroup (G : Type*) [Group G] :
    commutator G = Group.verbalSubgroup G {FreeGroup.commutatorWord} := by
  rw [← Subgroup.top_lowerCentralSeries_one, ← FreeGroup.nilpotentWord_one,
    Group.verbalSubgroup_singleton_nilpotentWord]

private lemma list_ofFn_prod_comm {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M) :
    (List.ofFn f).prod = ∏ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ m ih => rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih]

private lemma freeGroup_list_ofFn_mem {G : Type*} [Group G] {n : ℕ} (K : Subgroup G)
    (f : Fin n → G) (hf : ∀ i, f i ∈ K) : (List.ofFn f).prod ∈ K :=
  K.list_prod_mem fun _ hx ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hf i

private lemma abPiHom_listOfFn_zpow {n : ℕ} (c : Fin n → ℤ) :
    FreeGroup.abPiHom n (List.ofFn fun i : Fin n ↦ FreeGroup.of i ^ c i).prod =
      Multiplicative.ofAdd c := by
  apply Multiplicative.toAdd.injective; ext j
  rw [map_list_prod, List.map_ofFn, list_ofFn_prod_comm]
  simp only [Function.comp_def, map_zpow, FreeGroup.abPiHom_of, ← ofAdd_zsmul, toAdd_prod,
    toAdd_ofAdd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
    mul_zero]
  simp

private lemma map_eq_of_le_forall_map {G : Type*} [Group G] [TopologicalSpace G]
    (K : Subgroup G) (Θ : G ≃ₜ* G)
    (hle : ∀ Ψ : G ≃ₜ* G, K ≤ K.map Ψ.toMulEquiv.toMonoidHom) :
    K.map Θ.toMulEquiv.toMonoidHom = K := by
  refine le_antisymm ?_ (hle Θ)
  have hsymm := Subgroup.map_mono (f := Θ.toMulEquiv.toMonoidHom) (hle Θ.symm)
  rwa [Subgroup.map_map, show Θ.toMulEquiv.toMonoidHom.comp Θ.symm.toMulEquiv.toMonoidHom =
    MonoidHom.id _ from by ext x; simp, Subgroup.map_id] at hsymm

/-- The underlying additive subgroup of `abSubmodule H` is the additive image of `H` under
abelianization. -/
@[simp]
theorem abSubmodule_toAddSubgroup {n : ℕ} (H : Subgroup (FreeGroup (Fin n))) :
    (abSubmodule H).toAddSubgroup = (H.map (FreeGroup.abPiHom n)).toAddSubgroup := by
  ext v; exact mem_abSubmodule

/-- Pulling back `abSubmodule H` along abelianization recovers `H` whenever `[F_n, F_n] ≤ H`. -/
theorem comap_abSubmodule_eq {n : ℕ} {H : Subgroup (FreeGroup (Fin n))}
    (hH : commutator (FreeGroup (Fin n)) ≤ H) :
    (abSubmodule H).toAddSubgroup.toSubgroup.comap (FreeGroup.abPiHom n) = H := by
  rw [abSubmodule_toAddSubgroup]; exact FreeGroup.comap_map_abPiHom_of_commutator_le hH

/-- A subgroup containing `[F_n, F_n]` has the same index as its abelianized image in `ℤⁿ`. -/
theorem abSubmodule_index_eq {n : ℕ} {H : Subgroup (FreeGroup (Fin n))}
    (hH : commutator (FreeGroup (Fin n)) ≤ H) :
    (abSubmodule H).toAddSubgroup.index = H.index := by
  rw [← AddSubgroup.index_toSubgroup,
    ← Subgroup.index_comap_of_surjective _ (FreeGroup.abPiHom_surjective n),
    comap_abSubmodule_eq hH]

/-- The abelianized image of a finite-index subgroup containing `[F_n, F_n]` has finite index. -/
theorem abSubmodule_finiteIndex {n : ℕ} {H : Subgroup (FreeGroup (Fin n))} [H.FiniteIndex]
    (hH : commutator (FreeGroup (Fin n)) ≤ H) : (abSubmodule H).toAddSubgroup.FiniteIndex := by
  rw [AddSubgroup.finiteIndex_iff, abSubmodule_index_eq hH]; exact Subgroup.index_ne_zero

/-- Abelianization intertwines `Aut(F_n)` with `GL_n(ℤ)` on `abSubmodule`. -/
theorem abSubmodule_map_aut {n : ℕ} (φ : MulAut (FreeGroup (Fin n)))
    (H : Subgroup (FreeGroup (Fin n))) :
    abSubmodule (H.map φ.toMonoidHom) =
      (abSubmodule H).map (FreeGroup.abGLHom n φ : Matrix (Fin n) (Fin n) ℤ).mulVecLin := by
  ext v; simp only [mem_abSubmodule, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    Submodule.mem_map, Matrix.mulVecLin_apply]; constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, hwv⟩
    refine ⟨Multiplicative.toAdd (FreeGroup.abPiHom n w), ⟨w, hw, rfl⟩, ?_⟩
    have h1 := FreeGroup.abPiHom_map_aut φ w; rw [hwv, FreeGroup.glMulAutPi_apply] at h1
    exact Multiplicative.ofAdd.injective h1.symm
  · rintro ⟨u, ⟨w, hw, hwu⟩, huv⟩; refine ⟨φ w, ⟨w, hw, rfl⟩, ?_⟩
    rw [FreeGroup.abPiHom_map_aut, hwu, FreeGroup.glMulAutPi_apply, toAdd_ofAdd, huv]

/-- Applying `abSubmodule` to the preimage of a submodule `M ≤ ℤⁿ` returns `M`. -/
theorem abSubmodule_comap_eq {n : ℕ} (M : Submodule ℤ (Fin n → ℤ)) :
    abSubmodule (M.toAddSubgroup.toSubgroup.comap (FreeGroup.abPiHom n)) = M := by
  ext v; simp only [mem_abSubmodule, Subgroup.mem_map, Subgroup.mem_comap]; constructor
  · rintro ⟨w, hw, hvw⟩; rwa [hvw] at hw
  · intro hv; obtain ⟨w, hw⟩ := FreeGroup.abPiHom_surjective n (Multiplicative.ofAdd v)
    exact ⟨w, hw.symm ▸ hv, hw⟩

/-! ### 1. Automatic Finite Index and Profinite Characteristicity (`sec:verbal`) -/

/-- **Lemma `lem:normal-fi` (`main.tex:1097-1112`)**: every nontrivial finitely generated normal
subgroup of `FreeGroup (Fin n)` (`1 ≤ n`) has finite index. -/
theorem finiteIndex_of_fg_of_normal {n : ℕ} (_hn : 1 ≤ n) {H : Subgroup (FreeGroup (Fin n))}
    (hH : H.FG) (hN : H.Normal) (hne : H ≠ ⊥) : H.FiniteIndex :=
  IsFreeGroup.finiteIndex_of_fg_of_normal hH hN hne

/-- **Proposition `prop:fi-automatic` (`main.tex:1117-1139`)**: a nontrivial finitely generated
subgroup of `FreeGroup (Fin n)` with `Aut(F̂_n)`-invariant closure is characteristic, of finite
index, and profinitely characteristic. -/
theorem characteristic_and_finiteIndex_of_profinite_invariant {n : ℕ}
    {H : Subgroup (FreeGroup (Fin n))} (hne : H ≠ ⊥) (hH : H.FG)
    (hinv : ∀ Θ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (FreeGroup (Fin n))) ≃ₜ*
        ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (FreeGroup (Fin n))),
      (completionClosure H).toSubgroup.map Θ.toMulEquiv.toMonoidHom =
        (completionClosure H).toSubgroup) :
    H.Characteristic ∧ H.FiniteIndex ∧ IsProfinitelyCharacteristic H := by
  have hchar : H.Characteristic := Subgroup.characteristic_iff_map_eq.mpr fun φ ↦ by
    have h1 := (Subgroup.isSeparable_iff_comap_topologicalClosure_eq _).mp
      (IsFreeGroup.isSeparable_of_fg _ (fg_map_aut hH φ))
    have h2 := (Subgroup.isSeparable_iff_comap_topologicalClosure_eq _).mp
      (IsFreeGroup.isSeparable_of_fg H hH)
    rw [← completionClosure_toSubgroup] at h1 h2
    calc H.map φ.toMonoidHom
        = (completionClosure (H.map φ.toMonoidHom)).toSubgroup.comap (etaH _) := h1.symm
      _ = (completionClosure H).toSubgroup.comap (etaH _) :=
            congrArg (Subgroup.comap (etaH _)) (by rw [completionClosure_map_aut, hinv _])
      _ = H := h2
  have hfi : H.FiniteIndex := IsFreeGroup.finiteIndex_of_fg_of_normal hH inferInstance hne
  exact ⟨hchar, hfi, (isProfinitelyCharacteristic_iff H).mpr ⟨hfi, hinv⟩⟩

/-- **Remark `rmk:fi-automatic` (`main.tex:1141-1147`)**: for `2 ≤ n`, `[F_n, F_n]` has
`Aut(F̂_n)`-invariant closure yet infinite index, and `⊥` also has invariant closure. -/
theorem commutator_profinite_invariant_infiniteIndex {n : ℕ} (hn : 2 ≤ n) :
    (∀ Θ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (FreeGroup (Fin n))) ≃ₜ*
        ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (FreeGroup (Fin n))),
      (completionClosure (commutator (FreeGroup (Fin n)))).toSubgroup.map
          Θ.toMulEquiv.toMonoidHom =
        (completionClosure (commutator (FreeGroup (Fin n)))).toSubgroup) ∧
    ¬ (commutator (FreeGroup (Fin n))).FiniteIndex ∧
    (∀ Θ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (FreeGroup (Fin n))) ≃ₜ*
        ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (FreeGroup (Fin n))),
      (completionClosure (⊥ : Subgroup (FreeGroup (Fin n)))).toSubgroup.map
          Θ.toMulEquiv.toMonoidHom =
        (completionClosure (⊥ : Subgroup (FreeGroup (Fin n)))).toSubgroup) := by
  refine ⟨fun Θ ↦ ?_, fun hfi ↦ ?_, fun Θ ↦ ?_⟩
  · rw [commutator_eq_verbalSubgroup]; exact completionClosure_verbalSubgroup_map_aut _ Θ
  · have : Finite (FreeGroup (Fin n) ⧸ commutator (FreeGroup (Fin n))) :=
      Subgroup.finite_quotient_of_finiteIndex
    let e := (QuotientGroup.quotientMulEquivOfEq (FreeGroup.ker_abPiHom n).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (FreeGroup.abPiHom n)
        (FreeGroup.abPiHom_surjective n))
    have : Finite (Multiplicative (Fin n → ℤ)) := Finite.of_equiv _ e.toEquiv
    have : Infinite (Multiplicative (Fin n → ℤ)) := Infinite.of_injective
      (fun k : ℤ ↦ Multiplicative.ofAdd fun _ : Fin n ↦ k)
      fun a b h ↦ congrFun (Multiplicative.ofAdd.injective h) ⟨0, by omega⟩
    exact not_finite (Multiplicative (Fin n → ℤ))
  · have hbot : (completionClosure (⊥ : Subgroup (FreeGroup (Fin n)))).toSubgroup = ⊥ := by
      rw [completionClosure_toSubgroup, Subgroup.map_bot]; apply SetLike.coe_injective
      rw [Subgroup.topologicalClosure_coe, Subgroup.coe_bot]; exact isClosed_singleton.closure_eq
    rw [hbot, Subgroup.map_bot]

/-- Every finite-index verbal subgroup of `FreeGroup (Fin n)` is profinitely characteristic
(`prop:verbal-invariant`). -/
theorem isProfinitelyCharacteristic_of_verbal_finiteIndex {α : Type*} {n : ℕ}
    (W : Set (FreeGroup α)) (hfi : (Group.verbalSubgroup (FreeGroup (Fin n)) W).FiniteIndex) :
    IsProfinitelyCharacteristic (Group.verbalSubgroup (FreeGroup (Fin n)) W) :=
  (isProfinitelyCharacteristic_iff _).mpr ⟨hfi,
    fun Θ ↦ completionClosure_verbalSubgroup_map_aut W Θ⟩

/-! ### 2. Examples of Finite-Index Verbal and Profinitely Characteristic Subgroups (`ex:verbal`) -/

/-- The kernel `F_n^m [F_n, F_n]` of `F_n → (ℤ/mℤ)^n` (`ex:verbal`, `main.tex:1155-1160`). -/
noncomputable def modMAbSubgroup (n m : ℕ) : Subgroup (FreeGroup (Fin n)) :=
  ((m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).toAddSubgroup.toSubgroup.comap (FreeGroup.abPiHom n)

theorem modMAbSubgroup_def (n m : ℕ) :
    modMAbSubgroup n m =
      ((m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).toAddSubgroup.toSubgroup.comap
        (FreeGroup.abPiHom n) := by rw [modMAbSubgroup]

@[simp]
theorem mem_modMAbSubgroup {n m : ℕ} {w : FreeGroup (Fin n)} :
    w ∈ modMAbSubgroup n m ↔ ∀ i : Fin n, (m : ℤ) ∣ FreeGroup.expSum i w := by
  rw [modMAbSubgroup_def, Subgroup.mem_comap, FreeGroup.abPiHom_apply]
  change (fun i ↦ FreeGroup.expSum i w) ∈ (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ)) ↔ _
  rw [Submodule.mem_smul_pointwise_iff_exists]; constructor
  · rintro ⟨f, -, hf⟩ i; exact ⟨f i, by simpa [mul_comm] using (congrFun hf i).symm⟩
  · intro h; choose f hf using h; exact ⟨f, trivial, funext fun i ↦ (hf i).symm⟩

private noncomputable def modMHom (n m : ℕ) :
    FreeGroup (Fin n) →* Multiplicative (Fin n → ZMod m) :=
  FreeGroup.lift fun i ↦ Multiplicative.ofAdd (Pi.single i (1 : ZMod m))

private lemma modMHom_apply (n m : ℕ) (w : FreeGroup (Fin n)) :
    modMHom n m w = Multiplicative.ofAdd (fun i ↦ (FreeGroup.expSum i w : ZMod m)) := by
  let r : Multiplicative (Fin n → ℤ) →* Multiplicative (Fin n → ZMod m) :=
    AddMonoidHom.toMultiplicative
      ({ toFun := fun v i ↦ (v i : ZMod m)
         map_zero' := (by ext i; simp)
         map_add' := fun _ _ ↦ (by ext i; simp) } : (Fin n → ℤ) →+ _)
  have hcomp : modMHom n m = r.comp (FreeGroup.abPiHom n) := by
    apply FreeGroup.ext_hom; intro i; apply Multiplicative.toAdd.injective; ext j
    simp only [modMHom, MonoidHom.comp_apply, FreeGroup.lift_apply_of, FreeGroup.abPiHom_of,
      toAdd_ofAdd, r]
    by_cases h : j = i <;> simp [h]
  rw [hcomp, MonoidHom.comp_apply, FreeGroup.abPiHom_apply]; rfl

private lemma modMHom_surjective (n m : ℕ) : Function.Surjective (modMHom n m) := fun y ↦ by
  choose z hz using fun i ↦ ZMod.intCast_surjective (Multiplicative.toAdd y i)
  refine ⟨(List.ofFn fun i : Fin n ↦ FreeGroup.of i ^ z i).prod, ?_⟩
  apply Multiplicative.toAdd.injective; ext j; rw [modMHom_apply, toAdd_ofAdd]
  have hab := abPiHom_listOfFn_zpow z; rw [FreeGroup.abPiHom_apply] at hab
  rw [congrFun (Multiplicative.ofAdd.injective hab) j, hz j]

theorem modMAbSubgroup_eq_ker (n m : ℕ) :
    modMAbSubgroup n m =
      (FreeGroup.lift fun i : Fin n ↦ Multiplicative.ofAdd (Pi.single i (1 : ZMod m))).ker := by
  ext w; change w ∈ modMAbSubgroup n m ↔ w ∈ (modMHom n m).ker
  rw [mem_modMAbSubgroup, MonoidHom.mem_ker, modMHom_apply, ← ofAdd_zero]
  simp only [Multiplicative.ofAdd.injective.eq_iff, funext_iff, Pi.zero_apply,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem modMAbSubgroup_eq_verbal (n m : ℕ) :
    modMAbSubgroup n m = Group.verbalSubgroup (FreeGroup (Fin n))
        {FreeGroup.of (0 : Fin 2) ^ m, FreeGroup.commutatorWord} ∧
    modMAbSubgroup n m = Group.verbalSubgroup (FreeGroup (Fin n)) {FreeGroup.exponentWord m} ⊔
        Group.verbalSubgroup (FreeGroup (Fin n)) {FreeGroup.commutatorWord} := by
  let W : Set (FreeGroup (Fin 2)) := {FreeGroup.of (0 : Fin 2) ^ m, FreeGroup.commutatorWord}
  have hker : modMAbSubgroup n m = (modMHom n m).ker := modMAbSubgroup_eq_ker n m
  have _ : (modMAbSubgroup n m).Normal := hker ▸ MonoidHom.normal_ker _
  have hV_le : Group.verbalSubgroup (FreeGroup (Fin n)) W ≤ modMAbSubgroup n m := by
    rw [hker, ← Group.satisfiesIdentitySet_quotient_iff]
    let e := QuotientGroup.quotientKerEquivOfSurjective (modMHom n m) (modMHom_surjective n m)
    rw [Group.satisfiesIdentitySet_iff]; rintro w (rfl | rfl)
    · rw [e.satisfiesIdentity_iff]; intro g; apply Multiplicative.toAdd.injective; ext i
      rw [FreeGroup.evalWord_pow, FreeGroup.evalWord_of, toAdd_pow, Pi.smul_apply, toAdd_one,
        Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    · rw [e.satisfiesIdentity_iff, Group.satisfiesIdentity_commutatorWord_iff_mul_comm]
      intro x y; exact mul_comm x y
  have hle_V : modMAbSubgroup n m ≤ Group.verbalSubgroup (FreeGroup (Fin n)) W := by
    intro w hw; rw [mem_modMAbSubgroup] at hw; choose c hc using hw
    let u : FreeGroup (Fin n) := (List.ofFn fun i : Fin n ↦ FreeGroup.of i ^ ((m : ℤ) * c i)).prod
    have huV : u ∈ Group.verbalSubgroup (FreeGroup (Fin n)) W :=
      freeGroup_list_ofFn_mem _ _ fun i ↦ by
        have hp := Group.evalWord_mem_verbalSubgroup (G := FreeGroup (Fin n)) (W := W)
          (Set.mem_insert (FreeGroup.of (0 : Fin 2) ^ m) {FreeGroup.commutatorWord})
          (fun _ ↦ FreeGroup.of i)
        have hp' : FreeGroup.of i ^ (m : ℤ) ∈ Group.verbalSubgroup (FreeGroup (Fin n)) W := by
          simpa using hp
        simpa [zpow_mul] using Subgroup.zpow_mem _ hp' (c i)
    have hdiff : w * u⁻¹ ∈ Group.verbalSubgroup (FreeGroup (Fin n)) W := by
      have hker' : w * u⁻¹ ∈ (FreeGroup.abPiHom n).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, abPiHom_listOfFn_zpow, FreeGroup.abPiHom_apply,
          show (fun i ↦ (m : ℤ) * c i) = fun i ↦ FreeGroup.expSum i w from
            funext fun i ↦ (hc i).symm, mul_inv_cancel]
      rw [FreeGroup.ker_abPiHom, commutator_eq_verbalSubgroup] at hker'
      exact Group.verbalSubgroup_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl))
        hker'
    simpa using Subgroup.mul_mem _ hdiff huV
  have h1 : modMAbSubgroup n m = Group.verbalSubgroup (FreeGroup (Fin n)) W :=
    le_antisymm hle_V hV_le
  have hsup : Group.verbalSubgroup (FreeGroup (Fin n)) W =
      Group.verbalSubgroup (FreeGroup (Fin n)) {FreeGroup.exponentWord m} ⊔
        Group.verbalSubgroup (FreeGroup (Fin n)) {FreeGroup.commutatorWord} := by
    apply le_antisymm
    · rw [Group.verbalSubgroup_eq_closure, Subgroup.closure_le]
      rintro _ ⟨_, ⟨v, rfl⟩, _, ⟨rfl | rfl, rfl⟩, g, rfl⟩
      · have hp := Group.evalWord_mem_verbalSubgroup (G := FreeGroup (Fin n))
          (W := {FreeGroup.exponentWord m})
          (Set.mem_singleton (FreeGroup.exponentWord m)) (fun _ ↦ g 0)
        exact Subgroup.mem_sup_left (by simpa using hp)
      · exact Subgroup.mem_sup_right (Group.evalWord_mem_verbalSubgroup (G := FreeGroup (Fin n))
          (W := {FreeGroup.commutatorWord}) (Set.mem_singleton FreeGroup.commutatorWord) g)
    · refine sup_le ?_ (Group.verbalSubgroup_mono (Set.singleton_subset_iff.mpr
        (Set.mem_insert_of_mem _ rfl)))
      rw [Group.verbalSubgroup_eq_closure, Subgroup.closure_le]
      rintro _ ⟨_, ⟨v, rfl⟩, _, ⟨rfl, rfl⟩, g, rfl⟩
      have hp := Group.evalWord_mem_verbalSubgroup (G := FreeGroup (Fin n)) (W := W)
        (Set.mem_insert (FreeGroup.of (0 : Fin 2) ^ m) {FreeGroup.commutatorWord}) (fun _ ↦ g 0)
      simpa using hp
  exact ⟨h1, h1.trans hsup⟩

theorem index_modMAbSubgroup {n m : ℕ} (hm : 0 < m) :
    (modMAbSubgroup n m).index = m ^ n ∧ (modMAbSubgroup n m).FiniteIndex := by
  have : NeZero m := ⟨hm.ne'⟩
  have hker := modMAbSubgroup_eq_ker n m
  have _ : (modMAbSubgroup n m).Normal := hker ▸ MonoidHom.normal_ker _
  have e := (QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective (modMHom n m) (modMHom_surjective n m))
  have hidx : (modMAbSubgroup n m).index = m ^ n := by
    rw [Subgroup.index_eq_card, Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd,
      Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  refine ⟨hidx, Subgroup.finiteIndex_iff.mpr ?_⟩; rw [hidx]; exact pow_ne_zero n hm.ne'

theorem isProfinitelyCharacteristic_modMAbSubgroup {n m : ℕ} (hm : 0 < m) :
    IsProfinitelyCharacteristic (modMAbSubgroup n m) := by
  have hfi := (index_modMAbSubgroup (n := n) hm).2
  rw [(modMAbSubgroup_eq_verbal n m).1] at hfi ⊢
  exact isProfinitelyCharacteristic_of_verbal_finiteIndex _ hfi

/-- The verbal subgroup `F_n^p γ_3(F_n)` (`ex:verbal`, `main.tex:1160-1162`). -/
def freeClassTwoExpP (n p : ℕ) : Subgroup (FreeGroup (Fin n)) :=
  Group.verbalSubgroup (FreeGroup (Fin n)) {FreeGroup.of (0 : Fin 3) ^ p, FreeGroup.nilpotentWord 2}

theorem freeClassTwoExpP_def (n p : ℕ) :
    freeClassTwoExpP n p =
      Group.verbalSubgroup (FreeGroup (Fin n))
        {FreeGroup.of (0 : Fin 3) ^ p, FreeGroup.nilpotentWord 2} := by rw [freeClassTwoExpP]

scoped instance instNormalFreeClassTwoExpP (n p : ℕ) : (freeClassTwoExpP n p).Normal := by
  rw [freeClassTwoExpP_def]; infer_instance

theorem freeClassTwoExpP_eq_sup (n p : ℕ) :
    freeClassTwoExpP n p = Group.verbalSubgroup (FreeGroup (Fin n)) {FreeGroup.exponentWord p} ⊔
        (⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries 2 := by
  rw [freeClassTwoExpP_def, ← Group.verbalSubgroup_singleton_nilpotentWord]
  apply le_antisymm
  · rw [Group.verbalSubgroup_eq_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨v, rfl⟩, _, ⟨rfl | rfl, rfl⟩, g, rfl⟩
    · have hp := Group.evalWord_mem_verbalSubgroup (G := FreeGroup (Fin n))
        (W := {FreeGroup.exponentWord p})
        (Set.mem_singleton (FreeGroup.exponentWord p)) (fun _ ↦ g 0)
      exact Subgroup.mem_sup_left (by simpa using hp)
    · exact Subgroup.mem_sup_right (Group.evalWord_mem_verbalSubgroup (G := FreeGroup (Fin n))
        (W := {FreeGroup.nilpotentWord 2}) (Set.mem_singleton (FreeGroup.nilpotentWord 2)) g)
  · refine sup_le ?_ (Group.verbalSubgroup_mono (Set.singleton_subset_iff.mpr
      (Set.mem_insert_of_mem _ rfl)))
    rw [Group.verbalSubgroup_eq_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨v, rfl⟩, _, ⟨rfl, rfl⟩, g, rfl⟩
    have hp := Group.evalWord_mem_verbalSubgroup (G := FreeGroup (Fin n))
      (W := {FreeGroup.of (0 : Fin 3) ^ p, FreeGroup.nilpotentWord 2})
      (Set.mem_insert (FreeGroup.of (0 : Fin 3) ^ p) {FreeGroup.nilpotentWord 2}) (fun _ ↦ g 0)
    simpa using hp

@[ext]
private structure HeisenbergFreeQuot (n p : ℕ) where
  vec : Fin n → ZMod p
  comm : { q : Fin n × Fin n // q.1 < q.2 } → ZMod p
  deriving DecidableEq

private instance instGroupHeisenbergFreeQuot (n p : ℕ) : Group (HeisenbergFreeQuot n p) where
  one := ⟨0, 0⟩
  mul x y := ⟨x.vec + y.vec, fun q ↦ x.comm q + y.comm q + x.vec q.1.1 * y.vec q.1.2⟩
  inv x := ⟨-x.vec, fun q ↦ -x.comm q + x.vec q.1.1 * x.vec q.1.2⟩
  mul_assoc x y z := HeisenbergFreeQuot.ext (add_assoc _ _ _) (funext fun q ↦ by
    change x.comm q + y.comm q + x.vec q.1.1 * y.vec q.1.2 + z.comm q +
      (x.vec q.1.1 + y.vec q.1.1) * z.vec q.1.2 = x.comm q + (y.comm q + z.comm q +
        y.vec q.1.1 * z.vec q.1.2) + x.vec q.1.1 * (y.vec q.1.2 + z.vec q.1.2); ring)
  one_mul x := HeisenbergFreeQuot.ext (zero_add _) (funext fun q ↦ by
    change (0 : ZMod p) + x.comm q + 0 * x.vec q.1.2 = x.comm q; simp)
  mul_one x := HeisenbergFreeQuot.ext (add_zero _) (funext fun q ↦ by
    change x.comm q + 0 + x.vec q.1.1 * 0 = x.comm q; simp)
  inv_mul_cancel x := HeisenbergFreeQuot.ext (neg_add_cancel _) (funext fun q ↦ by
    change -x.comm q + x.vec q.1.1 * x.vec q.1.2 + x.comm q + (-x.vec q.1.1) * x.vec q.1.2 = 0
    ring)

private lemma card_heisenbergFreeQuot (n p : ℕ) :
    Nat.card (HeisenbergFreeQuot n p) = p ^ (n + Nat.choose n 2) := by
  let eI : { q : Fin n × Fin n // q.1 < q.2 } ≃ Σ j : Fin n, Fin j.1 :=
    ⟨fun q ↦ ⟨q.1.2, ⟨q.1.1, q.2⟩⟩, fun r ↦ ⟨(⟨r.2.1, r.2.2.trans r.1.2⟩, r.1), r.2.2⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hI : Fintype.card { q : Fin n × Fin n // q.1 < q.2 } = Nat.choose n 2 := by
    rw [Fintype.card_congr eI, Fintype.card_sigma]; simp_rw [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k), Finset.sum_range_id, Nat.choose_two_right]
  have eH : HeisenbergFreeQuot n p ≃
      (Fin n → ZMod p) × ({ q : Fin n × Fin n // q.1 < q.2 } → ZMod p) :=
    ⟨fun g ↦ (g.vec, g.comm), fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr eH, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, hI, pow_add]

private lemma heisenberg_pow {n p : ℕ} (x : HeisenbergFreeQuot n p) :
    ∀ k : ℕ, (x ^ k).vec = (fun i ↦ (k : ZMod p) * x.vec i) ∧ ∀ q, (x ^ k).comm q =
      (k : ZMod p) * x.comm q + ((k * (k - 1) / 2 : ℕ) : ZMod p) * (x.vec q.1.1 * x.vec q.1.2)
  | 0 => ⟨funext fun _ ↦ by simp; rfl, fun q ↦ by simp; rfl⟩
  | k + 1 => by
    obtain ⟨hv, hc⟩ := heisenberg_pow x k; rw [pow_succ]
    refine ⟨funext fun i ↦ ?_, fun q ↦ ?_⟩
    · change (x ^ k).vec i + x.vec i = ((k + 1 : ℕ) : ZMod p) * x.vec i; rw [hv]; push_cast; ring
    · have htri : k * (k - 1) / 2 + k = (k + 1) * k / 2 := by
        rw [← Nat.add_mul_div_left _ _ (by decide : 0 < 2)]; congr 1
        cases k with | zero => simp | succ m => rw [Nat.add_sub_cancel]; ring
      change (x ^ k).comm q + x.comm q + (x ^ k).vec q.1.1 * x.vec q.1.2 = _
      rw [hc q, hv, Nat.add_sub_cancel, ← htri]; push_cast; ring

private lemma heisenberg_pow_p_eq_one {n p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (x : HeisenbergFreeQuot n p) : x ^ p = 1 := by
  obtain ⟨hv, hc⟩ := heisenberg_pow x p
  rcases hp.eq_two_or_odd with rfl | hodd; · exact (hp2 rfl).elim
  obtain ⟨m, hm⟩ := Nat.odd_iff.mpr hodd
  have htri : p * (p - 1) / 2 = p * m := by
    have : p * (p - 1) = 2 * (p * m) := by rw [hm, Nat.add_sub_cancel]; ring
    rw [this, Nat.mul_div_right _ (by decide)]
  apply HeisenbergFreeQuot.ext
  · rw [hv]; ext i; simp; rfl
  · ext q; rw [hc q, htri]; simp; rfl

private lemma heisenberg_comm_central {n p : ℕ} (x y z : HeisenbergFreeQuot n p) :
    ⁅⁅x, y⁆, z⁆ = 1 := by
  have hvec : ⁅x, y⁆.vec = 0 := by
    ext i; change x.vec i + y.vec i + (-x.vec i) + (-y.vec i) = 0; ring
  refine commutatorElement_eq_one_iff_mul_comm.mpr (HeisenbergFreeQuot.ext ?_ ?_)
  · ext i; change ⁅x, y⁆.vec i + z.vec i = z.vec i + ⁅x, y⁆.vec i; simp [hvec]
  · ext q; change ⁅x, y⁆.comm q + z.comm q + ⁅x, y⁆.vec q.1.1 * z.vec q.1.2 =
      z.comm q + ⁅x, y⁆.comm q + z.vec q.1.1 * ⁅x, y⁆.vec q.1.2; rw [hvec]; simp [add_comm]

private def heisenbergHom (n p : ℕ) : FreeGroup (Fin n) →* HeisenbergFreeQuot n p :=
  FreeGroup.lift fun i ↦ ⟨Pi.single i (1 : ZMod p), 0⟩

private def heisenbergVecHom (n p : ℕ) :
    HeisenbergFreeQuot n p →* Multiplicative (Fin n → ZMod p) :=
  ⟨⟨fun g ↦ Multiplicative.ofAdd g.vec, rfl⟩, fun _ _ ↦ rfl⟩

private lemma heisenbergHom_comm_gen {n p : ℕ} (q : { q : Fin n × Fin n // q.1 < q.2 }) :
    heisenbergHom n p ⁅FreeGroup.of q.1.1, FreeGroup.of q.1.2⁆ =
      ⟨0, fun r ↦ if r = q then 1 else 0⟩ := by
  rw [_root_.map_commutatorElement]
  let a := heisenbergHom n p (FreeGroup.of q.1.1); let b := heisenbergHom n p (FreeGroup.of q.1.2)
  have ha : a = ⟨Pi.single q.1.1 (1 : ZMod p), 0⟩ := FreeGroup.lift_apply_of
  have hb : b = ⟨Pi.single q.1.2 (1 : ZMod p), 0⟩ := FreeGroup.lift_apply_of
  change a * b * a⁻¹ * b⁻¹ = _
  have hab : a * b = ⟨a.vec + b.vec, fun r ↦ if r = q then 1 else 0⟩ := by
    apply HeisenbergFreeQuot.ext; · rfl
    · ext r; rw [ha, hb]
      change (0 : ZMod p) + 0 + (Pi.single q.1.1 (1 : ZMod p) : Fin n → ZMod p) r.1.1 *
        (Pi.single q.1.2 (1 : ZMod p) : Fin n → ZMod p) r.1.2 = if r = q then 1 else 0
      rw [zero_add, zero_add]; by_cases hr : r = q; · subst hr; simp
      · rcases (by by_contra h; push Not at h; exact hr (Subtype.ext (Prod.ext h.1 h.2)) :
            r.1.1 ≠ q.1.1 ∨ r.1.2 ≠ q.1.2) with h1 | h2
        · simp [Pi.single_apply, h1, hr]
        · simp [Pi.single_apply, h2, hr]
  have hba : b * a = ⟨a.vec + b.vec, 0⟩ := by
    apply HeisenbergFreeQuot.ext; · exact add_comm _ _
    · ext r; rw [ha, hb]
      change (0 : ZMod p) + 0 + (Pi.single q.1.2 (1 : ZMod p) : Fin n → ZMod p) r.1.1 *
        (Pi.single q.1.1 (1 : ZMod p) : Fin n → ZMod p) r.1.2 = 0
      rw [zero_add, zero_add]; by_cases h1 : r.1.1 = q.1.2
      · have h2 : r.1.2 ≠ q.1.1 := by have := r.2; have := q.2; intro h; omega
        simp [Pi.single_apply, h2]
      · simp [Pi.single_apply, h1]
  rw [show a * b * a⁻¹ * b⁻¹ = (a * b) * (b * a)⁻¹ by group, hab, hba]
  apply HeisenbergFreeQuot.ext
  · ext i; change (a.vec i + b.vec i) + -(a.vec i + b.vec i) = 0; ring
  · ext r; change (if r = q then (1 : ZMod p) else 0) + (-(0 : ZMod p) +
      (a.vec r.1.1 + b.vec r.1.1) * (a.vec r.1.2 + b.vec r.1.2)) +
      (a.vec r.1.1 + b.vec r.1.1) * -(a.vec r.1.2 + b.vec r.1.2) = if r = q then 1 else 0; ring

private lemma heisenbergHom_comm_list {n p : ℕ} [NeZero p]
    (d : { q : Fin n × Fin n // q.1 < q.2 } → ZMod p) :
    ∀ l : List { q : Fin n × Fin n // q.1 < q.2 }, l.Nodup →
      heisenbergHom n p (l.map fun q ↦ ⁅FreeGroup.of q.1.1, FreeGroup.of q.1.2⁆ ^ (d q).val).prod =
        ⟨0, fun r ↦ if r ∈ l then d r else 0⟩
  | [], _ => by simp; rfl
  | q :: t, hnt => by
    rw [List.nodup_cons] at hnt; have ih := heisenbergHom_comm_list d t hnt.2
    have hq : heisenbergHom n p (⁅FreeGroup.of q.1.1, FreeGroup.of q.1.2⁆ ^ (d q).val) =
        ⟨0, fun r ↦ if r = q then d q else 0⟩ := by
      rw [map_pow, heisenbergHom_comm_gen]
      have h1 := heisenberg_pow ⟨0, fun r ↦ if r = q then (1 : ZMod p) else 0⟩ (d q).val
      apply HeisenbergFreeQuot.ext; · rw [h1.1]; ext i; simp
      · ext r; rw [h1.2 r]; change ((d q).val : ZMod p) * (if r = q then 1 else 0) + _ * (0 * 0) = _
        by_cases hrq : r = q <;> simp [hrq]
    rw [List.map_cons, List.prod_cons, map_mul, hq, ih]; apply HeisenbergFreeQuot.ext
    · exact zero_add 0
    · ext r; change (if r = q then d q else 0) + (if r ∈ t then d r else 0) + 0 * 0 =
        if r ∈ q :: t then d r else 0
      simp only [mul_zero, add_zero]; by_cases hrq : r = q
      · subst hrq; simp [hnt.1]
      · simp [hrq]

private lemma heisenbergHom_surjective {n p : ℕ} [NeZero p] :
    Function.Surjective (heisenbergHom n p) := fun ⟨u, c⟩ ↦ by
  let w₁ : FreeGroup (Fin n) :=
    (List.ofFn fun i : Fin n ↦ FreeGroup.of i ^ ((u i).val : ℤ)).prod
  have hcomp : (heisenbergVecHom n p).comp (heisenbergHom n p) = modMHom n p := by
    apply FreeGroup.ext_hom; intro i; rfl
  have hw₁_vec : (heisenbergHom n p w₁).vec = u := by
    have h := congrArg Multiplicative.toAdd (DFunLike.congr_fun hcomp w₁)
    change (heisenbergHom n p w₁).vec = Multiplicative.toAdd (modMHom n p w₁) at h
    rw [h, modMHom_apply, toAdd_ofAdd]
    have hab := abPiHom_listOfFn_zpow (fun i : Fin n ↦ ((u i).val : ℤ))
    rw [FreeGroup.abPiHom_apply] at hab
    ext i; have hi := congrFun (Multiplicative.ofAdd.injective hab) i
    change ((FreeGroup.expSum i w₁ : ℤ) : ZMod p) = u i
    dsimp [w₁]; rw [hi, Int.cast_natCast, ZMod.natCast_zmod_val]
  let d : { q : Fin n × Fin n // q.1 < q.2 } → ZMod p := c - (heisenbergHom n p w₁).comm
  let l := List.ofFn (Fintype.equivFin { q : Fin n × Fin n // q.1 < q.2 }).symm
  let w₂ : FreeGroup (Fin n) :=
    (l.map fun q ↦ ⁅FreeGroup.of q.1.1, FreeGroup.of q.1.2⁆ ^ (d q).val).prod
  have hw₂ : heisenbergHom n p w₂ = ⟨0, d⟩ := by
    rw [show w₂ = _ from rfl,
      heisenbergHom_comm_list d l (List.nodup_ofFn.mpr (Fintype.equivFin _).symm.injective)]
    congr 1; ext r
    have hm : r ∈ l :=
      List.mem_ofFn.mpr ⟨Fintype.equivFin _ r, (Fintype.equivFin _).symm_apply_apply r⟩
    simp [hm]
  refine ⟨w₁ * w₂, ?_⟩; rw [map_mul, hw₂]; apply HeisenbergFreeQuot.ext
  · change (heisenbergHom n p w₁).vec + 0 = u; rw [add_zero, hw₁_vec]
  · ext q; change (heisenbergHom n p w₁).comm q + d q + (heisenbergHom n p w₁).vec q.1.1 * 0 = c q
    dsimp [d]; ring

private lemma quotient_pow_mul_comm {G : Type*} [Group G]
    (hN : ∀ x y z : G, ⁅⁅x, y⁆, z⁆ = 1) (x y : G) :
    ∀ k : ℕ, x ^ k * y = y * x ^ k * ⁅x, y⁆ ^ k
  | 0 => by simp
  | k + 1 => by
    have hc : ∀ z, ⁅x, y⁆ * z = z * ⁅x, y⁆ :=
      fun z ↦ commutatorElement_eq_one_iff_mul_comm.mp (hN x y z)
    have h1 : x * y = y * x * ⁅x, y⁆ := by
      have hxy : ⁅x, y⁆ * (y * x) = x * y := by group
      rw [← hxy, hc]
    calc x ^ (k + 1) * y = (x ^ k * y) * x * ⁅x, y⁆ := by rw [pow_succ, mul_assoc, h1]; group
      _ = y * x ^ k * (⁅x, y⁆ ^ k * x) * ⁅x, y⁆ := by
          rw [quotient_pow_mul_comm hN x y k]; simp only [mul_assoc]
      _ = (y * (x ^ k * x)) * (⁅x, y⁆ ^ k * ⁅x, y⁆) := by
          rw [Commute.pow_left (hc x) k]; simp only [mul_assoc]
      _ = y * x ^ (k + 1) * ⁅x, y⁆ ^ (k + 1) := by rw [← pow_succ, ← pow_succ]

private lemma quotient_pow_mod {G : Type*} [Group G] {p : ℕ} (hz : ∀ g : G, g ^ p = 1)
    (g : G) (k : ℕ) : g ^ (k % p) = g ^ k := by
  have h1 := congrArg (g ^ ·) (Nat.div_add_mod k p)
  rwa [pow_add, pow_mul, hz g, one_pow, one_mul] at h1

private def descProdQ {n p : ℕ} {Q : Type*} [Group Q] (a : Fin n → Q) :
    ∀ k : ℕ, k ≤ n → (Fin n → ZMod p) → Q
  | 0, _, _ => 1
  | k + 1, hk, u => a ⟨k, hk⟩ ^ (u ⟨k, hk⟩).val * descProdQ a k (Nat.le_of_lt hk) u

private lemma descProdQ_zero {n p : ℕ} {Q : Type*} [Group Q] (a : Fin n → Q) :
    ∀ k (hk : k ≤ n), descProdQ a k hk (0 : Fin n → ZMod p) = 1
  | 0, _ => rfl
  | k + 1, hk => by simp [descProdQ, descProdQ_zero a k (Nat.le_of_lt hk)]

private lemma descProdQ_update_gt {n p : ℕ} {Q : Type*} [Group Q] (a : Fin n → Q) (i : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n) (_ : ¬ (i : ℕ) < k) (u : Fin n → ZMod p),
      descProdQ a k hk (u + Pi.single i 1) = descProdQ a k hk u
  | 0, _, _, _ => rfl
  | k + 1, hk, hlt, u => by
    have hki : (⟨k, hk⟩ : Fin n) ≠ i :=
      fun h ↦ absurd (congrArg Fin.val h) (by change k ≠ (i : ℕ); omega)
    simp only [descProdQ, Pi.add_apply, Pi.single_eq_of_ne hki, add_zero]
    rw [descProdQ_update_gt a i k (Nat.le_of_lt hk) (by omega)]

private lemma descProdQ_exists_mul_a {n p : ℕ} {Q : Type*} [Group Q] [NeZero p]
    (a : Fin n → Q) (hcen : ∀ x y z : Q, ⁅⁅x, y⁆, z⁆ = 1) (hpow : ∀ g : Q, g ^ p = 1)
    (cProd : ({ q : Fin n × Fin n // q.1 < q.2 } → ZMod p) → Subgroup.center Q)
    (hcProd_zero : cProd 0 = 1) (hcProd_add : ∀ c d, cProd (c + d) = cProd c * cProd d)
    (hcProd_comm : ∀ x y : Fin n, ∀ m : ℕ, ∃ d, (⁅a x, a y⁆ ^ m : Q) = (cProd d : Q))
    (i : Fin n) : ∀ (k : ℕ) (hk : k ≤ n) (u : Fin n → ZMod p), ∃ c, descProdQ a k hk u * a i =
      (if (i : ℕ) < k then descProdQ a k hk (u + Pi.single i 1) else a i * descProdQ a k hk u) *
        (cProd c : Q)
  | 0, _, u => ⟨0, by simp [descProdQ, hcProd_zero]⟩
  | k + 1, hk, u => by
    obtain ⟨c₁, ih⟩ := descProdQ_exists_mul_a a hcen hpow cProd hcProd_zero hcProd_add hcProd_comm
      i k (Nat.le_of_lt hk) u
    by_cases hlt : (i : ℕ) < k
    · have hne : (⟨k, hk⟩ : Fin n) ≠ i :=
        fun h ↦ absurd (congrArg Fin.val h) (by change k ≠ (i : ℕ); omega)
      refine ⟨c₁, ?_⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_of_lt hlt) h]
      simp only [descProdQ, mul_assoc]; rw [ih, ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
        Pi.add_apply, Pi.single_eq_of_ne hne, add_zero]
    · rcases eq_or_lt_of_le (Nat.le_of_not_lt hlt) with hki | hki
      · refine ⟨c₁, ?_⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : (i : ℕ) < k + 1) h]
        simp only [descProdQ, mul_assoc]
        rw [ih, ite_eq_right_iff.mpr fun h ↦ absurd h hlt,
          descProdQ_update_gt a i k (Nat.le_of_lt hk) hlt u,
          show (⟨k, hk⟩ : Fin n) = i from Fin.ext hki, Pi.add_apply, Pi.single_eq_same]
        have hp_i : a i ^ (u i).val * a i = a i ^ (u i + 1).val := by
          rw [← pow_succ, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod,
            quotient_pow_mod hpow]
        rw [← mul_assoc, ← mul_assoc, hp_i, mul_assoc]
      · obtain ⟨d, hd⟩ := hcProd_comm ⟨k, hk⟩ i (u ⟨k, hk⟩).val; refine ⟨d + c₁, ?_⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ (i : ℕ) < k + 1)]
        simp only [descProdQ, mul_assoc]; rw [ih, ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
        have hstep := quotient_pow_mul_comm hcen (a ⟨k, hk⟩) (a i) (u ⟨k, hk⟩).val
        have hcomm_d : (cProd d : Q) * descProdQ a k (Nat.le_of_lt hk) u =
            descProdQ a k (Nat.le_of_lt hk) u * (cProd d : Q) := (cProd d).2.comm _
        calc a ⟨k, hk⟩ ^ (u ⟨k,
          hk⟩).val * (a i * descProdQ a k (Nat.le_of_lt hk) u * (cProd c₁ : Q))
            = (a ⟨k, hk⟩ ^ (u ⟨k, hk⟩).val * a i) * descProdQ a k (Nat.le_of_lt hk) u *
                (cProd c₁ : Q) := by simp only [mul_assoc]
          _ = a i * a ⟨k, hk⟩ ^ (u ⟨k, hk⟩).val *
                ((cProd d : Q) * descProdQ a k (Nat.le_of_lt hk) u) * (cProd c₁ : Q) := by
              rw [hstep, hd]; simp only [mul_assoc]
          _ = a i * (a ⟨k, hk⟩ ^ (u ⟨k, hk⟩).val *
                (descProdQ a k (Nat.le_of_lt hk) u * (cProd (d + c₁) : Q))) := by
              rw [hcomm_d, hcProd_add, Subgroup.coe_mul]; simp only [mul_assoc]

private lemma ker_heisenbergHom {n p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    (heisenbergHom n p).ker = freeClassTwoExpP n p := by
  have : Fact p.Prime := ⟨hp⟩
  let W : Set (FreeGroup (Fin 3)) := {FreeGroup.of (0 : Fin 3) ^ p, FreeGroup.nilpotentWord 2}
  let V := Group.verbalSubgroup (FreeGroup (Fin n)) W
  have hdef : freeClassTwoExpP n p = V := freeClassTwoExpP_def n p
  rw [hdef]
  let Q := FreeGroup (Fin n) ⧸ V
  have hle : V ≤ (heisenbergHom n p).ker := by
    rw [← Group.satisfiesIdentitySet_quotient_iff]
    let rng := (heisenbergHom n p).range
    have hsat : Group.SatisfiesIdentitySet (HeisenbergFreeQuot n p) W := by
      rw [Group.satisfiesIdentitySet_iff]; rintro w (rfl | rfl) g
      · rw [FreeGroup.evalWord_pow, FreeGroup.evalWord_of]
        exact heisenberg_pow_p_eq_one hp hp2 (g 0)
      · rw [FreeGroup.evalWord_nilpotentWord_succ, FreeGroup.nilpotentWord_one,
          FreeGroup.evalWord_commutatorWord_eq_commutatorElement]
        exact heisenberg_comm_central (g 0) (g 1) (g 2)
    exact fun w hw ↦
      ((QuotientGroup.quotientKerEquivRange (heisenbergHom n p)).symm.satisfiesIdentity_iff).mp
        ((hsat w hw).of_injective rng.subtype rng.subtype_injective)
  let ψbar : Q →* HeisenbergFreeQuot n p := QuotientGroup.lift V (heisenbergHom n p) hle
  have hQsat : Group.SatisfiesIdentitySet Q W :=
    Group.satisfiesIdentitySet_quotient_verbalSubgroup _ _
  have hpow : ∀ q : Q, q ^ p = 1 := fun q ↦ by
    simpa using hQsat (FreeGroup.of (0 : Fin 3) ^ p) (Set.mem_insert _ _) (fun _ ↦ q)
  have hcen : ∀ x y z : Q, ⁅⁅x, y⁆, z⁆ = 1 := fun x y z ↦ by
    have h := hQsat (FreeGroup.nilpotentWord 2) (Set.mem_insert_of_mem _ rfl) ![x, y, z]
    rw [FreeGroup.evalWord_nilpotentWord_succ, FreeGroup.nilpotentWord_one,
      FreeGroup.evalWord_commutatorWord_eq_commutatorElement] at h
    exact h
  let a : Fin n → Q := fun i ↦ QuotientGroup.mk (FreeGroup.of i)
  let cElem : { q : Fin n × Fin n // q.1 < q.2 } → Subgroup.center Q := fun q ↦
    ⟨⁅a q.1.1, a q.1.2⁆, Subgroup.mem_center_iff.mpr fun z ↦
      (commutatorElement_eq_one_iff_mul_comm.mp (hcen _ _ z)).symm⟩
  let : CommMonoid (Subgroup.center Q) := { mul_comm := fun x y ↦ Subtype.ext (x.2.comm y.1) }
  let cProd : ({ q : Fin n × Fin n // q.1 < q.2 } → ZMod p) → Subgroup.center Q :=
    fun c ↦ ∏ q, cElem q ^ (c q).val
  have hcProd_zero : cProd 0 = 1 := Finset.prod_eq_one fun _ _ ↦ by simp
  have hcProd_add : ∀ c d, cProd (c + d) = cProd c * cProd d := fun c d ↦ by
    simp only [cProd, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun q _ ↦ ?_
    apply Subtype.ext; push_cast; rw [← pow_add, Pi.add_apply, ZMod.val_add, quotient_pow_mod hpow]
  have hcProd_comm : ∀ x y : Fin n, ∀ m : ℕ, ∃ d, (⁅a x, a y⁆ ^ m : Q) = (cProd d : Q) := by
    intro x y m
    have hsingle : ∀ (q₀ : { q : Fin n × Fin n // q.1 < q.2 }) (v : ZMod p),
        (cProd (Pi.single q₀ v) : Q) = (cElem q₀ ^ v.val : Q) := fun q₀ v ↦ by
      have hp1 : cProd (Pi.single q₀ v) = cElem q₀ ^ v.val :=
        (Finset.prod_eq_single q₀
          (fun q _ hne ↦ by rw [Pi.single_eq_of_ne hne, ZMod.val_zero, pow_zero])
          (fun h ↦ absurd (Finset.mem_univ q₀) h)).trans (by rw [Pi.single_eq_same])
      simpa using congrArg Subtype.val hp1
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · refine ⟨Pi.single ⟨(x, y), hxy⟩ (m : ZMod p), ?_⟩
      rw [hsingle, ZMod.val_natCast, quotient_pow_mod hpow]
    · exact ⟨0, by rw [hcProd_zero]; simp⟩
    · refine ⟨Pi.single ⟨(y, x), hyx⟩ (-(m : ZMod p)), ?_⟩; rw [hsingle]
      have hsum := congrArg Subtype.val (hcProd_add
        (Pi.single ⟨(y, x), hyx⟩ (-(m : ZMod p))) (Pi.single ⟨(y, x), hyx⟩ (m : ZMod p)))
      rw [← Pi.single_add, neg_add_cancel, Pi.single_zero, hcProd_zero, Subgroup.coe_mul,
        hsingle, hsingle] at hsum
      have hpos : (cElem ⟨(y, x), hyx⟩ ^ (m : ZMod p).val : Q) = ⁅a y, a x⁆ ^ m := by
        rw [ZMod.val_natCast, quotient_pow_mod hpow]
      rw [hpos, ← commutatorElement_inv (a x) (a y), inv_pow] at hsum
      exact inv_inv (⁅a x, a y⁆ ^ m) ▸ (eq_inv_of_mul_eq_one_left hsum.symm).symm
  have hmul_a : ∀ (u : Fin n → ZMod p) (c) (i : Fin n),
      ∃ u' c', (descProdQ a n le_rfl u * (cProd c : Q)) * a i =
        descProdQ a n le_rfl u' * (cProd c' : Q) := fun u c i ↦ by
    obtain ⟨d, hd⟩ := descProdQ_exists_mul_a a hcen hpow cProd hcProd_zero hcProd_add hcProd_comm
      i n le_rfl u
    rw [ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h] at hd
    refine ⟨u + Pi.single i 1, d + c, ?_⟩
    rw [mul_assoc, (cProd c).2.comm (a i), ← mul_assoc, hd, mul_assoc, ← Subgroup.coe_mul,
      ← hcProd_add]
  have hmul_inv : ∀ (u : Fin n → ZMod p) (c) (i : Fin n),
      ∃ u' c', (descProdQ a n le_rfl u * (cProd c : Q)) * (a i)⁻¹ =
        descProdQ a n le_rfl u' * (cProd c' : Q) := fun u c i ↦ by
    rw [inv_eq_of_mul_eq_one_right (by rw [← pow_succ', Nat.sub_add_cancel hp.pos, hpow])]
    have hstep : ∀ k : ℕ, ∀ (u : Fin n → ZMod p) (c), ∃ (u' : Fin n → ZMod p), ∃ c',
        (descProdQ a n le_rfl u * (cProd c : Q)) * a i ^ k =
          descProdQ a n le_rfl u' * (cProd c' : Q) := by
      intro k; induction k with
      | zero => intro u c; exact ⟨u, c, by simp⟩
      | succ k ih =>
        intro u c; obtain ⟨u₁, c₁, h1⟩ := ih u c; obtain ⟨u₂, c₂, h2⟩ := hmul_a u₁ c₁ i
        exact ⟨u₂, c₂, by rw [pow_succ, ← mul_assoc, h1, h2]⟩
    exact hstep (p - 1) u c
  have hy_gen : ∀ y : FreeGroup (Fin n), ∀ u c, ∃ u' c',
      (descProdQ a n le_rfl u * (cProd c : Q)) * (QuotientGroup.mk y : Q) =
        descProdQ a n le_rfl u' * (cProd c' : Q) := fun y ↦ by
    induction y using FreeGroup.induction_on with
    | one => intro u c; exact ⟨u, c, by simp⟩
    | of i => exact fun u c ↦ hmul_a u c i
    | inv_of i _ => exact fun u c ↦ hmul_inv u c i
    | mul z₁ z₂ ih₁ ih₂ =>
      intro u c; rw [QuotientGroup.mk_mul, ← mul_assoc]
      obtain ⟨u₁, c₁, h₁⟩ := ih₁ u c; rw [h₁]; exact ih₂ u₁ c₁
  have hgen : ∀ w : FreeGroup (Fin n), ∃ u c,
      (QuotientGroup.mk w : Q) = descProdQ a n le_rfl u * (cProd c : Q) := fun w ↦ by
    simpa [descProdQ_zero, hcProd_zero] using hy_gen w 0 0
  let desc : HeisenbergFreeQuot n p → Q := fun g ↦ descProdQ a n le_rfl g.vec * (cProd g.comm : Q)
  have hdesc_surj : Function.Surjective desc := fun q ↦ by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨u, c, hwc⟩ := hgen w; exact ⟨⟨u, c⟩, hwc.symm⟩
  have hψ_surj : Function.Surjective ψbar := fun g ↦ by
    obtain ⟨w, hw⟩ := heisenbergHom_surjective g; exact ⟨QuotientGroup.mk w, hw⟩
  have : Finite (HeisenbergFreeQuot n p) :=
    Nat.finite_of_card_ne_zero (by rw [card_heisenbergFreeQuot]; exact pow_ne_zero _ hp.ne_zero)
  have : Finite Q := Finite.of_surjective desc hdesc_surj
  let : Fintype Q := Fintype.ofFinite Q
  let : Fintype (HeisenbergFreeQuot n p) := Fintype.ofFinite (HeisenbergFreeQuot n p)
  have hcard_eq : Fintype.card Q = Fintype.card (HeisenbergFreeQuot n p) :=
    le_antisymm (Fintype.card_le_of_surjective desc hdesc_surj)
      (Fintype.card_le_of_surjective ψbar hψ_surj)
  have hψ_inj : Function.Injective ψbar :=
    ((Fintype.bijective_iff_surjective_and_card ψbar).mpr ⟨hψ_surj, hcard_eq⟩).1
  refine le_antisymm (fun w hw ↦ ?_) hle; rw [MonoidHom.mem_ker] at hw
  exact (QuotientGroup.eq_one_iff w).mp (hψ_inj (hw.trans (map_one ψbar).symm))

theorem index_freeClassTwoExpP {n p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    (freeClassTwoExpP n p).index = p ^ (n + Nat.choose n 2) ∧
      (freeClassTwoExpP n p).FiniteIndex := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hker := ker_heisenbergHom (n := n) hp hp2
  have e := (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (heisenbergHom n p) heisenbergHom_surjective)
  have hidx : (freeClassTwoExpP n p).index = p ^ (n + Nat.choose n 2) := by
    rw [Subgroup.index_eq_card, Nat.card_congr e.toEquiv, card_heisenbergFreeQuot]
  refine ⟨hidx, Subgroup.finiteIndex_iff.mpr ?_⟩; rw [hidx]; exact pow_ne_zero _ hp.ne_zero

theorem isProfinitelyCharacteristic_freeClassTwoExpP {n p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    IsProfinitelyCharacteristic (freeClassTwoExpP n p) := by
  have hfi := (index_freeClassTwoExpP (n := n) hp hp2).2; rw [freeClassTwoExpP_def] at hfi ⊢
  exact isProfinitelyCharacteristic_of_verbal_finiteIndex _ hfi

theorem nonabelian_quotient_freeClassTwoExpP {n p : ℕ} (hn : 2 ≤ n) (hp : Nat.Prime p)
    (hp2 : p ≠ 2) : ∃ x y : FreeGroup (Fin n) ⧸ freeClassTwoExpP n p, x * y ≠ y * x := by
  have : Fact p.Prime := ⟨hp⟩
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  let x0 : FreeGroup (Fin n) ⧸ freeClassTwoExpP n p := QuotientGroup.mk (FreeGroup.of i0)
  let x1 : FreeGroup (Fin n) ⧸ freeClassTwoExpP n p := QuotientGroup.mk (FreeGroup.of i1)
  refine ⟨x0, x1, fun h ↦ ?_⟩
  have hcomm : ⁅FreeGroup.of i0, FreeGroup.of i1⁆ ∈ freeClassTwoExpP n p := by
    rw [← QuotientGroup.eq_one_iff, commutatorElement_def]
    change x0 * x1 * x0⁻¹ * x1⁻¹ = 1
    rw [h]; group
  rw [← ker_heisenbergHom hp hp2, MonoidHom.mem_ker] at hcomm
  let q0 : { q : Fin n × Fin n // q.1 < q.2 } := ⟨(i0, i1), Nat.zero_lt_one⟩
  have hval := congrArg (fun g : HeisenbergFreeQuot n p ↦ g.comm q0)
    ((heisenbergHom_comm_gen q0).symm.trans hcomm)
  simp [show (1 : HeisenbergFreeQuot n p).comm q0 = 0 from rfl] at hval

private lemma completionClosure_iInf_finiteIndex {G : Type u} [Group G] {ι : Type*} [Finite ι]
    (K : ι → Subgroup G) (hK : ∀ i, (K i).FiniteIndex) :
    (completionClosure (⨅ i, K i)).toSubgroup = ⨅ i, (completionClosure (K i)).toSubgroup := by
  apply le_antisymm
  · exact le_iInf fun i ↦ by
      rw [completionClosure_toSubgroup, completionClosure_toSubgroup]
      exact Subgroup.topologicalClosure_mono (Subgroup.map_mono (iInf_le K i))
  · have hopen : IsOpen (⋂ i, ((completionClosure (K i)).toSubgroup : Set (Comp G))) := by
      have : Fintype ι := Fintype.ofFinite ι
      exact isOpen_iInter_of_finite fun i ↦ isOpen_completionClosure (K i)
    intro z hz; rw [completionClosure_toSubgroup, ← SetLike.mem_coe,
      Subgroup.topologicalClosure_coe]
    change z ∈ closure ((⨅ i, K i).map (etaH G) : Set (Comp G)); rw [mem_closure_iff]
    intro W hW hzW
    have hzI : z ∈ ⋂ i, ((completionClosure (K i)).toSubgroup : Set (Comp G)) := by
      simpa only [← Subgroup.coe_iInf, SetLike.mem_coe] using hz
    obtain ⟨_, ⟨hwW, hwU⟩, g, rfl⟩ :=
      (ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of G)).inter_open_nonempty
        (W ∩ ⋂ i, ((completionClosure (K i)).toSubgroup : Set (Comp G)))
        (hW.inter hopen) ⟨z, hzW, hzI⟩
    refine ⟨etaF G g, hwW, g, Subgroup.mem_iInf.mpr fun i ↦ ?_, rfl⟩; have _ := hK i
    have heq := (Subgroup.isSeparable_iff_comap_topologicalClosure_eq (K i)).mp
      (Subgroup.IsSeparable.of_finiteIndex (K i))
    rw [← completionClosure_toSubgroup] at heq; rw [← heq]; exact Set.mem_iInter.mp hwU i

private lemma completionClosure_ker_continuousHom {G : Type u} [Group G] {Q : Type*} [Group Q]
    [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q] (f : G →* Q) :
    (completionClosure f.ker).toSubgroup =
      ((TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv G Q).symm f).toMonoidHom.ker := by
  let π := (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv G Q).symm f; apply le_antisymm
  · rw [completionClosure_toSubgroup]
    refine Subgroup.topologicalClosure_minimal _ ?_
      ((isClosed_discrete ({1} : Set Q)).preimage π.continuous)
    rintro _ ⟨x, hx, rfl⟩; change π (etaF G x) = 1
    rw [TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn]; exact hx
  · intro z hz; rw [completionClosure_toSubgroup, ← SetLike.mem_coe,
    Subgroup.topologicalClosure_coe]
    change z ∈ closure (f.ker.map (etaH G) : Set (Comp G)); rw [mem_closure_iff]
    intro W hW hzW
    obtain ⟨_, ⟨hxW, hx1⟩, g, rfl⟩ :=
      (ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of G)).inter_open_nonempty
        (W ∩ π ⁻¹' {1}) (hW.inter ((isOpen_discrete {1}).preimage π.continuous)) ⟨z, hzW, hz⟩
    refine ⟨etaF G g, hxW, g, ?_, rfl⟩; change f g = 1
    rw [← TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn G Q f g]; exact hx1

theorem isProfinitelyCharacteristic_charEpiKer {n : ℕ} (G : Type*) [Group G] [Finite G] :
    IsProfinitelyCharacteristic (charEpiKer (FreeGroup (Fin n)) G) := by
  let F := FreeGroup (Fin n)
  have hfi : (charEpiKer F G).FiniteIndex := Group.KCharacteristicSubgroup_finiteIndex F G
  refine (isProfinitelyCharacteristic_iff _).mpr ⟨hfi, fun Θ ↦ ?_⟩
  let S := { f : F →* G // Function.Surjective f }
  have : Finite (F →* G) := Group.finite_monoidHom_of_fg_of_finite F G
  have : Finite S := Subtype.finite
  have hcl_eq : (completionClosure (charEpiKer F G)).toSubgroup =
      ⨅ φ : S, (completionClosure φ.1.ker).toSubgroup := by
    rw [show charEpiKer F G = ⨅ φ : S, φ.1.ker from Group.KCharacteristicSubgroup_def F G]
    exact completionClosure_iInf_finiteIndex (fun φ : S ↦ φ.1.ker) fun φ ↦
      Subgroup.finiteIndex_ker φ.1
  let : TopologicalSpace G := ⊥; have : DiscreteTopology G := ⟨rfl⟩
  let eqG := TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv F G
  refine map_eq_of_le_forall_map _ Θ fun Ψ ↦ ?_
  rw [hcl_eq]; change ⨅ φ : S, _ ≤ Ψ.toMulEquiv.mapSubgroup _
  rw [OrderIso.map_iInf]; refine le_iInf fun φ ↦ ?_
  let π' : Comp F →ₜ* G := (eqG.symm φ.1).comp (Ψ.symm : Comp F →ₜ* Comp F)
  let φ' : F →* G := eqG π'
  have hφ'_surj : Function.Surjective φ' := fun g ↦ by
    obtain ⟨x, hx⟩ := φ.2 g
    have hz : π' (Ψ (etaF F x)) = g := by
      change eqG.symm φ.1 (Ψ.symm (Ψ (etaF F x))) = g
      rw [Ψ.symm_apply_apply,
        TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn, hx]
    obtain ⟨_, hmem, y, rfl⟩ :=
      (ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of F)).inter_open_nonempty
        (π' ⁻¹' {g}) ((isOpen_discrete {g}).preimage π'.continuous) ⟨Ψ (etaF F x), hz⟩
    refine ⟨y, ?_⟩; change (eqG π') y = g
    rw [TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_apply]; exact hmem
  have hmap_ker : Ψ.toMulEquiv.mapSubgroup (completionClosure φ.1.ker).toSubgroup =
      (completionClosure (⟨φ', hφ'_surj⟩ : S).1.ker).toSubgroup := by
    change (completionClosure φ.1.ker).toSubgroup.map Ψ.toMulEquiv.toMonoidHom = _
    rw [completionClosure_ker_continuousHom φ.1, completionClosure_ker_continuousHom φ',
      Equiv.symm_apply_apply]
    ext z; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MonoidHom.mem_ker]; constructor
    · rintro ⟨w, hw, rfl⟩; change (eqG.symm φ.1) (Ψ.symm (Ψ w)) = 1
      rw [Ψ.symm_apply_apply]; exact hw
    · intro hz; exact ⟨Ψ.symm z, hz, Ψ.apply_symm_apply z⟩
  rw [hmap_ker]; exact iInf_le (fun φ : S ↦ (completionClosure φ.1.ker).toSubgroup) ⟨φ', hφ'_surj⟩

/-- The intersection `F_n(d)` of all finite-index subgroups of `FreeGroup (Fin n)` of index at
most `d` (`ex:verbal`, `main.tex:1184-1185`). -/
def indexLeInf (n d : ℕ) : Subgroup (FreeGroup (Fin n)) :=
  ⨅ K : { K : Subgroup (FreeGroup (Fin n)) // K.index ≤ d ∧ K.FiniteIndex }, K.1

theorem indexLeInf_def (n d : ℕ) :
    indexLeInf n d =
      ⨅ K : { K : Subgroup (FreeGroup (Fin n)) // K.index ≤ d ∧ K.FiniteIndex }, K.1 := by
  rw [indexLeInf]

@[simp]
theorem mem_indexLeInf {n d : ℕ} {w : FreeGroup (Fin n)} :
    w ∈ indexLeInf n d ↔
      ∀ K : Subgroup (FreeGroup (Fin n)), K.index ≤ d → K.FiniteIndex → w ∈ K := by
  rw [indexLeInf_def, Subgroup.mem_iInf]
  exact ⟨fun h K hd hfi ↦ h ⟨K, hd, hfi⟩, fun h ⟨K, hd, hfi⟩ ↦ h K hd hfi⟩

private noncomputable def permHomOfFiniteIndex {G : Type*} [Group G] (K : Subgroup G)
    [K.FiniteIndex] : G →* Equiv.Perm (Fin K.index) :=
  let hpos : 0 < K.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero
  let e0 : (G ⧸ K) ≃ Fin K.index := Finite.equivFinOfCardEq (by rw [← Subgroup.index_eq_card])
  let e : (G ⧸ K) ≃ Fin K.index := e0.trans (Equiv.swap (e0 (QuotientGroup.mk (1 : G))) ⟨0, hpos⟩)
  ({ toFun := Equiv.permCongr e
     map_one' := (by ext i; simp)
     map_mul' := fun _ _ ↦ (by ext i; simp) } : Equiv.Perm (G ⧸ K) →* Equiv.Perm (Fin K.index)).comp
    (MulAction.toPermHom G (G ⧸ K))

private lemma mem_iff_permHomOfFiniteIndex {G : Type*} [Group G] (K : Subgroup G)
    [K.FiniteIndex] (g : G) :
    g ∈ K ↔ permHomOfFiniteIndex K g ⟨0, Nat.pos_of_ne_zero Subgroup.index_ne_zero⟩ =
      ⟨0, Nat.pos_of_ne_zero Subgroup.index_ne_zero⟩ := by
  let hpos : 0 < K.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero
  let e0 : (G ⧸ K) ≃ Fin K.index := Finite.equivFinOfCardEq (by rw [← Subgroup.index_eq_card])
  let z0 : Fin K.index := ⟨0, hpos⟩
  let e : (G ⧸ K) ≃ Fin K.index := e0.trans (Equiv.swap (e0 (QuotientGroup.mk (1 : G))) z0)
  have he1 : e (QuotientGroup.mk (1 : G)) = z0 := by simp [e]
  change g ∈ K ↔ (Equiv.permCongr e (MulAction.toPerm g)) z0 = z0
  rw [Equiv.permCongr_apply, ← Equiv.eq_symm_apply, e.symm_apply_eq.mpr he1.symm]
  change g ∈ K ↔ QuotientGroup.mk (g * 1) = QuotientGroup.mk (1 : G)
  rw [mul_one, QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff]

private lemma finite_subgroup_index_le {G : Type*} [Group G] [Group.FG G] (d : ℕ) :
    Finite { K : Subgroup G // K.index ≤ d ∧ K.FiniteIndex } := by
  let S := Σ k : Fin (d + 1), (G →* Equiv.Perm (Fin k.1))
  have : ∀ k : Fin (d + 1), Finite (G →* Equiv.Perm (Fin k.1)) :=
    fun k ↦ Group.finite_monoidHom_of_fg_of_finite G _
  have : Finite S := Finite.instSigma
  let encode : { K : Subgroup G // K.index ≤ d ∧ K.FiniteIndex } → S := fun K ↦
    have _ := K.2.2; ⟨⟨K.1.index, Nat.lt_succ_of_le K.2.1⟩, permHomOfFiniteIndex K.1⟩
  refine Finite.of_injective encode fun K₁ K₂ heq ↦ ?_
  have _ := K₁.2.2; have _ := K₂.2.2; apply Subtype.ext; ext g
  rw [mem_iff_permHomOfFiniteIndex K₁.1 g, mem_iff_permHomOfFiniteIndex K₂.1 g]
  have key : ∀ {a b : ℕ} (_ : a = b) (f₁ : G →* Equiv.Perm (Fin a))
      (f₂ : G →* Equiv.Perm (Fin b)) (_ : HEq f₁ f₂) (ha : 0 < a) (hb : 0 < b),
      (f₁ g ⟨0, ha⟩ = ⟨0, ha⟩ ↔ f₂ g ⟨0, hb⟩ = ⟨0, hb⟩) := by
    rintro a _ rfl f₁ f₂ rfl _ _; rfl
  exact key (congrArg (fun p : S ↦ p.1.1) heq) (encode K₁).2 (encode K₂).2
    (Sigma.ext_iff.mp heq).2 _ _

theorem isProfinitelyCharacteristic_inf_index_le {n d : ℕ} (_hd : 1 ≤ d) :
    IsProfinitelyCharacteristic (indexLeInf n d) := by
  let F := FreeGroup (Fin n); let I := { K : Subgroup F // K.index ≤ d ∧ K.FiniteIndex }
  have : Finite I := finite_subgroup_index_le d
  have hfi : (indexLeInf n d).FiniteIndex := by
    rw [indexLeInf_def]; exact Subgroup.finiteIndex_iInf fun K : I ↦ K.2.2
  have hcl : (completionClosure (indexLeInf n d)).toSubgroup =
      ⨅ K : I, (completionClosure K.1).toSubgroup := by
    rw [indexLeInf_def]
    exact completionClosure_iInf_finiteIndex (fun K : I ↦ K.1) fun K : I ↦ K.2.2
  have hd_rng : DenseRange (etaH F) := ProfiniteGrp.ProfiniteCompletion.denseRange (G :=
    GrpCat.of F)
  let J := { U : OpenSubgroup (Comp F) // U.toSubgroup.index ≤ d }
  have hcl_open : (completionClosure (indexLeInf n d)).toSubgroup = ⨅ U : J, U.1.toSubgroup := by
    rw [hcl]; apply le_antisymm
    · refine le_iInf fun U ↦ ?_; let K : Subgroup F := U.1.toSubgroup.comap (etaH F)
      have hK_idx : K.index = U.1.toSubgroup.index :=
        Subgroup.index_comap_of_denseRange hd_rng U.1.isOpen
      have hK_fi : K.FiniteIndex := by
        have _ := OpenSubgroup.finiteIndex_toSubgroup U.1
        rw [Subgroup.finiteIndex_iff, hK_idx]; exact Subgroup.index_ne_zero
      have hK_cl : (completionClosure K).toSubgroup ≤ U.1.toSubgroup := by
        rw [completionClosure_toSubgroup]; exact Subgroup.topologicalClosure_minimal _
          (Subgroup.map_comap_le (etaH F) U.1.toSubgroup) U.1.isClosed
      exact (iInf_le (fun K : I ↦ (completionClosure K.1).toSubgroup)
        ⟨K, hK_idx ▸ U.2, hK_fi⟩).trans hK_cl
    · refine le_iInf fun K : I ↦ ?_; have _ := K.2.2
      let U : OpenSubgroup (Comp F) :=
        { toSubgroup := (completionClosure K.1).toSubgroup, isOpen' :=
          isOpen_completionClosure K.1 }
      have hU_idx : U.toSubgroup.index ≤ d := by
        have hcomap : U.toSubgroup.comap (etaH F) = K.1 := by
          have heq := (Subgroup.isSeparable_iff_comap_topologicalClosure_eq K.1).mp
            (Subgroup.IsSeparable.of_finiteIndex K.1)
          rwa [← completionClosure_toSubgroup] at heq
        have hidx := Subgroup.index_comap_of_denseRange hd_rng U.isOpen
        rw [hcomap] at hidx; exact hidx ▸ K.2.1
      exact iInf_le (fun U : J ↦ U.1.toSubgroup) ⟨U, hU_idx⟩
  refine (isProfinitelyCharacteristic_iff _).mpr ⟨hfi,
    fun Θ ↦ map_eq_of_le_forall_map _ Θ fun Ψ ↦ ?_⟩
  rw [hcl_open]; change ⨅ U : J, U.1.toSubgroup ≤ Ψ.toMulEquiv.mapSubgroup _
  rw [OrderIso.map_iInf]; refine le_iInf fun U ↦ ?_
  let U' : OpenSubgroup (Comp F) :=
    { toSubgroup := U.1.toSubgroup.map Ψ.toMulEquiv.toMonoidHom
      isOpen' := Ψ.toHomeomorph.isOpen_image.mpr U.1.isOpen }
  have hU'_idx : U'.toSubgroup.index ≤ d := by
    have he : U'.toSubgroup = U.1.toSubgroup.comap Ψ.symm.toMulEquiv.toMonoidHom := by
      ext x; simp only [U', Subgroup.mem_map, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy,
        fun hx ↦ ⟨Ψ.symm x, hx, Ψ.apply_symm_apply x⟩⟩
    rw [he, Subgroup.index_comap_of_surjective _ Ψ.symm.surjective]; exact U.2
  exact iInf_le (fun U : J ↦ U.1.toSubgroup) ⟨U', hU'_idx⟩

/-- Every index-`2` subgroup contains the commutator subgroup. -/
theorem commutator_le_of_index_two {G : Type*} [Group G] {K : Subgroup G} (hK : K.index = 2) :
    commutator G ≤ K := by
  have _ : K.Normal := Subgroup.normal_of_index_eq_two hK
  have hcard : Nat.card (G ⧸ K) = 2 := by rw [← Subgroup.index_eq_card, hK]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcyc : IsCyclic (G ⧸ K) := isCyclic_of_prime_card hcard
  rw [commutator_def, Subgroup.commutator_le]; intro x _ y _
  rw [← QuotientGroup.eq_one_iff]; change (QuotientGroup.mk' K) ⁅x, y⁆ = 1
  rw [_root_.map_commutatorElement,
    commutatorElement_eq_one_iff_mul_comm]; exact hcyc.commGroup.mul_comm _ _

private lemma exists_surj_zmod2_of_index_two {G : Type*} [Group G] (K : Subgroup G)
    (hK : K.index = 2) : ∃ φ : G →* Multiplicative (ZMod 2), Function.Surjective φ ∧ φ.ker = K := by
  classical
  have _ : K.Normal := Subgroup.normal_of_index_eq_two hK
  have hcard : Nat.card (G ⧸ K) = 2 := by rw [← Subgroup.index_eq_card, hK]
  have : Finite (G ⧸ K) := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  let : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K)
  have hcardF : Fintype.card (G ⧸ K) = 2 := by rw [← Nat.card_eq_fintype_card, hcard]
  have hpair : ∀ x y : G ⧸ K, x ≠ 1 → y ≠ 1 → x = y := fun x y hx hy ↦ by
    by_contra hxy; have h3 : ({1, x, y} : Finset (G ⧸ K)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hxy]
      · simp [hx.symm, hy.symm]
    have hle := Finset.card_le_univ ({1, x, y} : Finset (G ⧸ K)); omega
  have hmul : ∀ x y : G ⧸ K, x ≠ 1 → y ≠ 1 → x * y = 1 := fun x y hx hy ↦ by
    rw [hpair x y hx hy]; by_contra hy2
    have heq : y * y = 1 * y := (hpair (y * y) y hy2 hy).trans (one_mul y).symm
    exact hy (mul_right_cancel heq)
  let f : (G ⧸ K) →* Multiplicative (ZMod 2) :=
    { toFun := fun q ↦ if q = 1 then 1 else Multiplicative.ofAdd 1
      map_one' := (by simp)
      map_mul' := fun x y ↦ by
        by_cases hx : x = 1 <;> by_cases hy : y = 1
        · simp [hx, hy]
        · simp [hx, hy]
        · simp [hx, hy]
        · simp only [hx, hy, ↓reduceIte, hmul x y hx hy]
          apply Multiplicative.toAdd.injective; simp only [toAdd_one, toAdd_mul, toAdd_ofAdd]
          decide }
  have hneK : ∃ g : G, g ∉ K := by
    by_contra h; push Not at h
    have htop : K = ⊤ := eq_top_iff.mpr fun g _ ↦ h g
    rw [htop, Subgroup.index_top] at hK; omega
  obtain ⟨g, hg⟩ := hneK
  have hf_surj : Function.Surjective f := fun z ↦ by
    rcases (by decide : ∀ x : Multiplicative (ZMod 2),
        x = 1 ∨ x = Multiplicative.ofAdd 1) z with rfl | rfl
    · exact ⟨1, map_one f⟩
    · have hg1 : (QuotientGroup.mk g : G ⧸ K) ≠ 1 := fun h ↦ hg ((QuotientGroup.eq_one_iff g).mp h)
      exact ⟨QuotientGroup.mk g, ite_eq_right_iff.mpr fun h ↦ absurd h hg1⟩
  refine ⟨f.comp (QuotientGroup.mk' K), hf_surj.comp (QuotientGroup.mk'_surjective K), ?_⟩
  ext w; change (if (QuotientGroup.mk w : G ⧸ K) = 1 then (1 : Multiplicative (ZMod 2))
    else Multiplicative.ofAdd 1) = 1 ↔ w ∈ K
  by_cases hw : (QuotientGroup.mk w : G ⧸ K) = 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h]
    exact ⟨fun _ ↦ (QuotientGroup.eq_one_iff w).mp hw, fun _ ↦ rfl⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw]
    exact ⟨fun h ↦ absurd h (by decide), fun hwK ↦ absurd ((QuotientGroup.eq_one_iff w).mpr hwK) hw⟩

theorem index_two_subgroups_count_and_nonchar {n : ℕ} (hn : 2 ≤ n) :
    Nat.card { K : Subgroup (FreeGroup (Fin n)) // K.index = 2 } = 2 ^ n - 1 ∧
    (∀ K : Subgroup (FreeGroup (Fin n)), K.index = 2 → ¬ K.Characteristic) ∧
    (⨅ K : { K : Subgroup (FreeGroup (Fin n)) // K.index = 2 }, K.1) = modMAbSubgroup n 2 ∧
    modMAbSubgroup n 2 = charEpiKer (FreeGroup (Fin n)) (Multiplicative (ZMod 2)) ∧
    IsProfinitelyCharacteristic (modMAbSubgroup n 2) := by
  let e : { K : Subgroup (FreeGroup (Fin n)) // K.index = 2 } ≃
      { M : Submodule ℤ (Fin n → ℤ) // M.toAddSubgroup.index = 2 } :=
    { toFun := fun K ↦ ⟨abSubmodule K.1,
      by rw [abSubmodule_index_eq (commutator_le_of_index_two K.2), K.2]⟩
      invFun := fun M ↦ ⟨M.1.toAddSubgroup.toSubgroup.comap (FreeGroup.abPiHom n), by
        rw [Subgroup.index_comap_of_surjective _ (FreeGroup.abPiHom_surjective n),
          AddSubgroup.index_toSubgroup]
        exact M.2⟩
      left_inv := fun K ↦ Subtype.ext (comap_abSubmodule_eq (commutator_le_of_index_two K.2))
      right_inv := fun M ↦ Subtype.ext (abSubmodule_comap_eq M.1) }
  have hcard : Nat.card { K : Subgroup (FreeGroup (Fin n)) // K.index = 2 } = 2 ^ n - 1 := by
    rw [Nat.card_congr e, Submodule.card_index_prime_eq_div Nat.prime_two]; simp
  have hnonchar : ∀ K : Subgroup (FreeGroup (Fin n)), K.index = 2 → ¬ K.Characteristic :=
    fun K hK hchar ↦ by
      have hcomm := commutator_le_of_index_two hK
      have hKfi : K.FiniteIndex := Subgroup.finiteIndex_iff.mpr (by rw [hK]; decide)
      have hMfi : (abSubmodule K).toAddSubgroup.FiniteIndex := abSubmodule_finiteIndex hcomm
      have hgl : ∀ γ : Matrix.GeneralLinearGroup (Fin n) ℤ,
          (abSubmodule K).map (γ : Matrix (Fin n) (Fin n) ℤ).mulVecLin = abSubmodule K := fun γ ↦ by
        obtain ⟨φ, hφ⟩ := FreeGroup.abGLHom_surjective n γ
        rw [← hφ, ← abSubmodule_map_aut φ K, (Subgroup.characteristic_iff_map_eq.mp hchar) φ]
      obtain ⟨m, hm, hmEq⟩ :=
        (Submodule.finiteIndex_glInt_invariant_iff_eq_smul_top (abSubmodule K)).mp hgl
      have hidxM : (abSubmodule K).toAddSubgroup.index = m ^ n := by
        rw [hmEq, ← AddSubgroup.index_toSubgroup,
          ← Subgroup.index_comap_of_surjective _ (FreeGroup.abPiHom_surjective n),
          ← modMAbSubgroup_def, (index_modMAbSubgroup hm).1]
      rw [abSubmodule_index_eq hcomm, hK] at hidxM
      rcases Nat.lt_trichotomy m 2 with hm1 | rfl | hm2
      · have hm_eq : m = 1 := by omega
        rw [hm_eq, one_pow] at hidxM; omega
      · have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn; omega
      · have : 2 ^ 2 < m ^ n := calc 2 ^ 2 < 2 ^ 2 + 1 := by omega
          _ ≤ m ^ 2 := by nlinarith
          _ ≤ m ^ n := Nat.pow_le_pow_right (by omega) hn
        omega
  have hinf : (⨅ K : { K : Subgroup (FreeGroup (Fin n)) // K.index = 2 }, K.1) =
      modMAbSubgroup n 2 := by
    apply le_antisymm
    · intro w hw; rw [Subgroup.mem_iInf] at hw; rw [mem_modMAbSubgroup]; intro i; by_contra hnot
      let πᵢ : FreeGroup (Fin n) →* Multiplicative (ZMod 2) :=
        FreeGroup.lift fun j ↦ if j = i then Multiplicative.ofAdd 1 else 1
      have hπᵢ_surj : Function.Surjective πᵢ := fun y ↦ by
        obtain ⟨k, rfl⟩ := ZMod.intCast_surjective (Multiplicative.toAdd y)
        refine ⟨FreeGroup.of i ^ k, ?_⟩; apply Multiplicative.toAdd.injective; simp [πᵢ]; rfl
      have hπᵢ_idx : πᵢ.ker.index = 2 := by
        have e := QuotientGroup.quotientKerEquivOfSurjective πᵢ hπᵢ_surj
        rw [Subgroup.index_eq_card, Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd,
          Nat.card_zmod]
      have hwK := hw ⟨πᵢ.ker, hπᵢ_idx⟩; rw [MonoidHom.mem_ker] at hwK
      have hπᵢ_w : πᵢ w = Multiplicative.ofAdd (FreeGroup.expSum i w : ZMod 2) := by
        have hcomp : πᵢ = (AddMonoidHom.toMultiplicative
            ({ toFun := fun v : Fin n → ℤ ↦ (v i : ZMod 2)
               map_zero' := (by simp)
               map_add' := fun _ _ ↦ (by simp) } : (Fin n → ℤ) →+ ZMod 2)).comp
              (FreeGroup.abPiHom n) := by
          apply FreeGroup.ext_hom; intro j; apply Multiplicative.toAdd.injective
          by_cases hji : j = i
          · subst hji; simp [πᵢ]
          · simp [πᵢ, hji]
        rw [hcomp, MonoidHom.comp_apply, FreeGroup.abPiHom_apply]; rfl
      rw [hπᵢ_w, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
        ZMod.intCast_zmod_eq_zero_iff_dvd] at hwK
      exact hnot hwK
    · refine le_iInf fun ⟨K, hK⟩ w hw ↦ ?_
      have hcomm := commutator_le_of_index_two hK
      have _ : K.Normal := Subgroup.normal_of_index_eq_two hK
      have hcardK : Nat.card (FreeGroup (Fin n) ⧸ K) = 2 := by rw [← Subgroup.index_eq_card, hK]
      have h2 : ∀ g : FreeGroup (Fin n), g ^ 2 ∈ K := fun g ↦ by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hcardK]; exact pow_card_eq_one'
      rw [mem_modMAbSubgroup] at hw; choose c hc using hw
      let u : FreeGroup (Fin n) := (List.ofFn fun i : Fin n ↦ FreeGroup.of i ^ ((2 : ℤ) * c i)).prod
      have huK : u ∈ K := freeGroup_list_ofFn_mem K _ fun i ↦ by
        have h2p : FreeGroup.of i ^ (2 : ℤ) ∈ K := by simpa using h2 (FreeGroup.of i)
        simpa [zpow_mul] using K.zpow_mem h2p (c i)
      have hdiff : w * u⁻¹ ∈ K := hcomm (by
        rw [← FreeGroup.ker_abPiHom, MonoidHom.mem_ker, map_mul, map_inv, abPiHom_listOfFn_zpow,
          FreeGroup.abPiHom_apply, show (fun i ↦ (2 : ℤ) * c i) = fun i ↦ FreeGroup.expSum i w from
            funext fun i ↦ (hc i).symm, mul_inv_cancel])
      simpa using K.mul_mem hdiff huK
  have hcharEpi : modMAbSubgroup n 2 =
    charEpiKer (FreeGroup (Fin n)) (Multiplicative (ZMod 2)) := by
    ext w; change w ∈ modMAbSubgroup n 2 ↔
      w ∈ Group.KCharacteristicSubgroup (FreeGroup (Fin n)) (Multiplicative (ZMod 2))
    rw [Group.mem_KCharacteristicSubgroup]; constructor
    · intro hw φ hφ
      have hker2 : φ.ker.index = 2 := by
        have e := QuotientGroup.quotientKerEquivOfSurjective φ hφ
        rw [Subgroup.index_eq_card, Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd,
          Nat.card_zmod]
      exact Subgroup.mem_iInf.mp (hinf.symm ▸ hw) ⟨φ.ker, hker2⟩
    · intro hφ; rw [← hinf, Subgroup.mem_iInf]; rintro ⟨K, hK⟩
      obtain ⟨φ, hφ_surj, hφ_ker⟩ := exists_surj_zmod2_of_index_two K hK
      exact (SetLike.ext_iff.mp hφ_ker w).mp (hφ φ hφ_surj)
  exact ⟨hcard, hnonchar, hinf, hcharEpi, isProfinitelyCharacteristic_modMAbSubgroup (by decide)⟩

/-! ### 3. Measure Detection (`thm:measure-detected`) -/

/-- **Theorem `thm:measure-detected` (`main.tex:1192-1214`)**: every profinitely characteristic
subgroup `H ≤ F_n` is measure-detected (and in particular setwise profinitely rigid). -/
theorem isMeasureDetected_of_isProfinitelyCharacteristic {n : ℕ} {H : Subgroup (FreeGroup (Fin n))}
    (hH : IsProfinitelyCharacteristic H) : IsMeasureDetected H ∧ IsSetwiseProfinitelyRigid H := by
  obtain ⟨hfi, hinv⟩ := (isProfinitelyCharacteristic_iff H).mp hH
  have hHfg : H.FG := subgroup_fg_of_finiteIndex H
  have hdet : IsMeasureDetected H := by
    rw [isMeasureDetected_iff]; intro L hL ⟨α, hα⟩
    obtain ⟨Θ, hΘ⟩ :=
      (areMeasureEquivalent_iff_exists_continuousMulEquiv_completion hHfg hL α).mp hα
    have h1 := (Subgroup.isSeparable_iff_comap_topologicalClosure_eq L).mp
      (IsFreeGroup.isSeparable_of_fg L hL)
    have h2 := (Subgroup.isSeparable_iff_comap_topologicalClosure_eq H).mp
      (IsFreeGroup.isSeparable_of_fg H hHfg)
    rw [← completionClosure_toSubgroup] at h1 h2
    calc L = (completionClosure L).toSubgroup.comap (etaH _) := h1.symm
      _ = (completionClosure H).toSubgroup.comap (etaH _) :=
            congrArg (Subgroup.comap (etaH _)) (by rw [completionClosure_eq_map_of_hΘ α Θ hΘ,
              hinv Θ])
      _ = H := h2
  refine ⟨hdet, ?_⟩; rw [isSetwiseProfinitelyRigid_iff]; intro L hL hmeq
  exact ⟨MulEquiv.refl _,
    by rw [(isMeasureDetected_iff H).mp hdet L hL hmeq]; exact Subgroup.map_id H⟩

/-- Finite-index verbal specialization of `thm:measure-detected`. -/
theorem isMeasureDetected_of_verbal_finiteIndex {α : Type*} {n : ℕ} (W : Set (FreeGroup α))
    (hfi : (Group.verbalSubgroup (FreeGroup (Fin n)) W).FiniteIndex) :
    IsMeasureDetected (Group.verbalSubgroup (FreeGroup (Fin n)) W) ∧
      IsSetwiseProfinitelyRigid (Group.verbalSubgroup (FreeGroup (Fin n)) W) :=
  isMeasureDetected_of_isProfinitelyCharacteristic
    (isProfinitelyCharacteristic_of_verbal_finiteIndex W hfi)

end Papers.arxiv_2602_12815
