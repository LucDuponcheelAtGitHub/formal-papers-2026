module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrey Mikhovich, "Continuous Comparison of Free Simplicial Prounipotent and Pro-p Resolutions",
arXiv:2609.21513 (v2), https://arxiv.org/abs/2609.21513. Original paper copyright (c) 2026 Andrey
Mikhovich, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2609_21513.Instantiations

/-!
# Section 5 Cogroup Instantiations on `F_p(S)` and `F_k(S)`

This module instantiates the Section 5 cogroup structure
`Papers.arxiv_2609_21513.FreeObjCogroup` on both concrete resolution categories:

* `Papers.arxiv_2609_21513.freeProPObjCogroup`: the cogroup structure on the free pro-`p`
  group `freeProPObjCat p S` in `ProPGrpCat.{u} p` defined by the convergent assignments
  `g_s ↦ j₁(g_s) j₂(g_s)` and `g_s ↦ g_s⁻¹`.
* `Papers.arxiv_2609_21513.freeProunipotentObjCogroup`: the cogroup structure on the free
  prounipotent group `freeProunipotentObj k S` in `ProunipotentGrpCat.{u} k` (`[CharZero k]`)
  defined via the Baker–Campbell–Hausdorff logarithm and continuous universal extension from
  `k^S`.
* `Papers.arxiv_2609_21513.freeProPObjHomGroup` and
  `Papers.arxiv_2609_21513.freeProunipotentObjHomGroup`: the resulting group structures on
  continuous morphism sets `Hom_{𝒞_p}(F_p(S), U)` and `Hom_{𝒞_k}(F_k(S), U)`.

## Source correspondence

* `Continuous_Comparison_revised4.tex` (`arXiv:2609.21513v2`):
  - Section 5 (`g_s \mapsto j_1(g_s) j_2(g_s)`, `g_s \mapsto g_s^{-1}`, cogroup structure on
    `F(S)` and group structure on `\mathrm{Hom}_{\mathcal C}(F(S), Y)`):
    `freeProPObjCogroup`, `freeProunipotentObjCogroup`, `freeProPObjHomGroup`,
    `freeProunipotentObjHomGroup`.
-/

public section

namespace Papers.arxiv_2609_21513

open CategoryTheory

universe u

section ProPCogroup

/-- Convergence of `s ↦ j₁(g_s) * j₂(g_s)` along `Filter.cofinite` in `F_p(S) ⨿ F_p(S)`. -/
theorem tendsto_proPCoprod_comul_gen (p : ℕ) (S : Type u) :
    Filter.Tendsto
      (fun s : S ↦
        (proPCoprod.inl p (freeProPObj p S) (freeProPObj p S)).hom (freeProPObj.of s) *
          (proPCoprod.inr p (freeProPObj p S) (freeProPObj p S)).hom (freeProPObj.of s))
      Filter.cofinite (nhds 1) := by
  let inl₁ := proPCoprod.inl p (freeProPObj p S) (freeProPObj p S)
  let inr₂ := proPCoprod.inr p (freeProPObj p S) (freeProPObj p S)
  have h1 : Filter.Tendsto (fun s : S ↦ inl₁.hom (freeProPObj.of s)) Filter.cofinite (nhds 1) := by
    have hcomp := (inl₁.hom.continuous.tendsto (1 : freeProPObj p S)).comp
      (freeProPObj.tendsto_of_cofinite_nhds_one p S)
    have h1' : inl₁.hom 1 = 1 := map_one inl₁.hom
    exact h1' ▸ hcomp
  have h2 : Filter.Tendsto (fun s : S ↦ inr₂.hom (freeProPObj.of s)) Filter.cofinite (nhds 1) := by
    have hcomp := (inr₂.hom.continuous.tendsto (1 : freeProPObj p S)).comp
      (freeProPObj.tendsto_of_cofinite_nhds_one p S)
    have h2' : inr₂.hom 1 = 1 := map_one inr₂.hom
    exact h2' ▸ hcomp
  have hmul := h1.mul h2
  have hmul1 : (1 : proPCoprod p (freeProPObj p S) (freeProPObj p S)) * 1 = 1 := mul_one 1
  exact hmul1 ▸ hmul

/-- Convergence of `s ↦ (g_s)⁻¹` along `Filter.cofinite` in `F_p(S)`. -/
theorem tendsto_freeProPObj_inv_gen (p : ℕ) (S : Type u) :
    Filter.Tendsto (fun s : S ↦ (freeProPObj.of (p := p) s)⁻¹) Filter.cofinite (nhds 1) := by
  have hinv := (freeProPObj.tendsto_of_cofinite_nhds_one p S).inv
  have h1 : (1 : freeProPObj p S)⁻¹ = 1 := inv_one
  exact h1 ▸ hinv

/-- **Section 5 cogroup structure on `F_p(S)`:** comultiplication `g_s ↦ j₁(g_s) j₂(g_s)` and
coinverse `g_s ↦ g_s⁻¹` constructed via `freeProPObj.liftConvergent`. -/
noncomputable def freeProPObjCogroup (p : ℕ) (S : Type u) :
    FreeObjCogroup (proPResolutionCat.{u} p) S where
  comul :=
    ProPGrpCat.ofHom
      (freeProPObj.liftConvergent p (isProP_proPCoprod p _ _)
        (fun s : S ↦
          (proPCoprod.inl p (freeProPObj p S) (freeProPObj p S)).hom (freeProPObj.of s) *
            (proPCoprod.inr p (freeProPObj p S) (freeProPObj p S)).hom (freeProPObj.of s))
        (tendsto_proPCoprod_comul_gen p S))
  coinv :=
    ProPGrpCat.ofHom
      (freeProPObj.liftConvergent p (isProP_freeProPObj p S)
        (fun s : S ↦ (freeProPObj.of (p := p) s)⁻¹)
        (tendsto_freeProPObj_inv_gen p S))
  comul_gen s := freeProPObj.liftConvergent_of p _ _ _ s
  coinv_gen s := freeProPObj.liftConvergent_of p _ _ _ s

/-- Concrete group structure on `Hom_{𝒞_p}(F_p(S), U)` induced by `freeProPObjCogroup`. -/
@[instance_reducible]
noncomputable def freeProPObjHomGroup (p : ℕ) (S : Type u) (U : ProPGrpCat.{u} p) :
    Group (freeProPObjCat p S ⟶ U) :=
  (freeProPObjCogroup p S).homGroup (proPResolutionCat p) U

end ProPCogroup

section ProunipotentCogroup

/-- Agreement of `freeProunipotentLieGen k s` with
`CompletedFreeLie.of k (S → k) (Pi.single s 1)`. -/
lemma freeProunipotentLieGen_eq_single (k : Type u) [Field k] {S : Type u}
    [DecidableEq S] (s : S) :
    freeProunipotentLieGen k s =
      @CompletedFreeLie.of k _ (S → k) _ _ (piDiscreteFieldTopology k S) (Pi.single s 1) := by
  let _ : TopologicalSpace (S → k) := piDiscreteFieldTopology k S
  change CompletedFreeLie.of k (S → k) _ = CompletedFreeLie.of k (S → k) _
  congr 1; ext t; by_cases hts : t = s <;> simp [hts]

private lemma prounipotentExp_neg (k : Type u) [Field k] [CharZero k]
    {𝔲 : Type u} [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲]
    (h𝔲 : IsPronilpotentLieAlg k 𝔲) (x : 𝔲) :
    ProunipotentExp.exp k 𝔲 h𝔲 (-x) = (ProunipotentExp.exp k 𝔲 h𝔲 x)⁻¹ := by
  refine Subtype.ext (funext fun J ↦ TauCeti.NilpotentBCHGroup.ext ?_)
  let _ : Group (TauCeti.NilpotentBCHGroup (𝔲 ⧸ J.ideal)) :=
    bchGroupOfLieIdeal J.ideal J.isNilpotent
  have _ : Module ℚ (𝔲 ⧸ J.ideal) :=
    Module.compHom (𝔲 ⧸ J.ideal) (algebraMap ℚ k)
  have _ : LieRing.IsNilpotent (𝔲 ⧸ J.ideal) := J.isNilpotent
  change (TauCeti.NilpotentBCHGroup.exp (J.ideal.mkQ (-x))).log =
    ((TauCeti.NilpotentBCHGroup.exp (J.ideal.mkQ x))⁻¹).log
  rw [map_neg, TauCeti.NilpotentBCHGroup.exp_neg]

/-- Continuous linear extension data on `k^S` inducing comultiplication on `F_k(S)`. -/
structure ComulLiftData (k : Type u) [Field k] [CharZero k] (S : Type u) where
  /-- Underlying `k`-linear map `k^S →ₗ[k] Lie(F_k(S) ⨿ F_k(S))`. -/
  baseLin : (S → k) →ₗ[k]
    (prounipotentCoprodObj (freeProunipotentObj k S) (freeProunipotentObj k S)).lie
  /-- Continuity of `baseLin` for the product topology on `k^S`. -/
  baseLin_cont :
    @Continuous (S → k)
      (prounipotentCoprodObj (freeProunipotentObj k S) (freeProunipotentObj k S)).lie
      (piDiscreteFieldTopology k S) _ baseLin
  /-- Action of `baseLin` on coordinate basis vectors `Pi.single s 1`. -/
  baseLin_single : ∀ [DecidableEq S] (s : S),
    baseLin (Pi.single s (1 : k)) =
      ProunipotentExp.log k _
        (prounipotentCoprodObj (freeProunipotentObj k S) (freeProunipotentObj k S)).isPronilpotent
        (ProunipotentExp.exp k _
            (prounipotentCoprodObj (freeProunipotentObj k S)
              (freeProunipotentObj k S)).isPronilpotent
            ((prounipotentCoprodInl (freeProunipotentObj k S) (freeProunipotentObj k S)).1
              (freeProunipotentLieGen k s)) *
          ProunipotentExp.exp k _
            (prounipotentCoprodObj (freeProunipotentObj k S)
              (freeProunipotentObj k S)).isPronilpotent
            ((prounipotentCoprodInr (freeProunipotentObj k S) (freeProunipotentObj k S)).1
              (freeProunipotentLieGen k s)))

/-- Construction of `ComulLiftData k S` via the pronilpotent inverse limit. -/
noncomputable def comulLiftData (k : Type u) [Field k] [CharZero k] (S : Type u) :
    ComulLiftData k S := by
  classical
  let _ : TopologicalSpace k := discreteFieldTopology k
  have _ : DiscreteTopology k := discreteTopology_discreteFieldTopology k
  let _ : TopologicalSpace (S → k) := piDiscreteFieldTopology k S
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup (S → k) := piDiscreteField_isTopologicalAddGroup k S
  let F := freeProunipotentObj k S
  let cop := prounipotentCoprodObj F F
  let inl₁ := prounipotentCoprodInl F F
  let inr₂ := prounipotentCoprodInr F F
  let z : S → cop.lie := fun s ↦
    ProunipotentExp.log k cop.lie cop.isPronilpotent
      (ProunipotentExp.exp k cop.lie cop.isPronilpotent
          (inl₁.1 (freeProunipotentLieGen k s)) *
        ProunipotentExp.exp k cop.lie cop.isPronilpotent
          (inr₂.1 (freeProunipotentLieGen k s)))
  have hopen : ∀ J : OpenNilpotentIdeal k cop.lie,
      ∃ supp : Finset S, ∀ s ∉ supp, J.ideal.mkQ (z s) = 0 := by
    intro J
    let U₁ : Set (S → k) := (inl₁.1 ∘ CompletedFreeLie.of k (S → k)) ⁻¹' (J.ideal : Set cop.lie)
    let U₂ : Set (S → k) := (inr₂.1 ∘ CompletedFreeLie.of k (S → k)) ⁻¹' (J.ideal : Set cop.lie)
    have hU : IsOpen (U₁ ∩ U₂) :=
      (J.isOpen.preimage (inl₁.2.comp (CompletedFreeLie.continuous_of k (S → k)))).inter
        (J.isOpen.preimage (inr₂.2.comp (CompletedFreeLie.continuous_of k (S → k))))
    have h0 : (0 : S → k) ∈ U₁ ∩ U₂ := by
      have hof0 : (CompletedFreeLie.of k (S → k) (0 : S → k) : F.lie) = (0 : F.lie) :=
        map_zero (CompletedFreeLie.of k (S → k))
      have h10 : inl₁.1 (0 : F.lie) = 0 := map_zero inl₁.1
      have h20 : inr₂.1 (0 : F.lie) = 0 := map_zero inr₂.1
      refine ⟨?_, ?_⟩
      · change inl₁.1 (CompletedFreeLie.of k (S → k) 0) ∈ J.ideal
        rw [hof0, h10]; exact J.ideal.zero_mem
      · change inr₂.1 (CompletedFreeLie.of k (S → k) 0) ∈ J.ideal
        rw [hof0, h20]; exact J.ideal.zero_mem
    rw [isOpen_pi_iff] at hU
    obtain ⟨supp, w, hw, hsupp⟩ := hU 0 h0
    refine ⟨supp, fun s hs ↦ ?_⟩
    have hsingle_mem : Pi.single s (1 : k) ∈ U₁ ∩ U₂ :=
      hsupp fun t ht ↦ by
        have ht' : t ∈ supp := Finset.mem_coe.mp ht
        have hts : t ≠ s := fun h ↦ hs (h ▸ ht')
        rw [Pi.single_eq_of_ne hts]
        exact (hw t ht').2
    have h1 : inl₁.1 (freeProunipotentLieGen k s) ∈ J.ideal := by
      rw [freeProunipotentLieGen_eq_single]; exact hsingle_mem.1
    have h2 : inr₂.1 (freeProunipotentLieGen k s) ∈ J.ideal := by
      rw [freeProunipotentLieGen_eq_single]; exact hsingle_mem.2
    let _ : Group (TauCeti.NilpotentBCHGroup (cop.lie ⧸ J.ideal)) :=
      bchGroupOfLieIdeal J.ideal J.isNilpotent
    have _ : Module ℚ (cop.lie ⧸ J.ideal) :=
      Module.compHom (cop.lie ⧸ J.ideal) (algebraMap ℚ k)
    have _ : LieRing.IsNilpotent (cop.lie ⧸ J.ideal) := J.isNilpotent
    have hexp_eq :
        (ProunipotentExp.exp k cop.lie cop.isPronilpotent (z s)).1 J =
          (ProunipotentExp.exp k cop.lie cop.isPronilpotent 0).1 J := by
      have hzexp :
          ProunipotentExp.exp k cop.lie cop.isPronilpotent (z s) =
            ProunipotentExp.exp k cop.lie cop.isPronilpotent
                (inl₁.1 (freeProunipotentLieGen k s)) *
              ProunipotentExp.exp k cop.lie cop.isPronilpotent
                (inr₂.1 (freeProunipotentLieGen k s)) :=
        (ProunipotentExp.expEquiv k cop.lie cop.isPronilpotent).apply_symm_apply _
      rw [hzexp]
      refine TauCeti.NilpotentBCHGroup.ext ?_
      have hm1 : J.ideal.mkQ (inl₁.1 (freeProunipotentLieGen k s)) = 0 :=
        (LieIdeal.mkQ_eq_zero J.ideal).mpr h1
      have hm2 : J.ideal.mkQ (inr₂.1 (freeProunipotentLieGen k s)) = 0 :=
        (LieIdeal.mkQ_eq_zero J.ideal).mpr h2
      change (TauCeti.NilpotentBCHGroup.exp (J.ideal.mkQ (inl₁.1 (freeProunipotentLieGen k s))) *
          TauCeti.NilpotentBCHGroup.exp (J.ideal.mkQ (inr₂.1 (freeProunipotentLieGen k s)))).log =
        (TauCeti.NilpotentBCHGroup.exp (J.ideal.mkQ 0)).log
      rw [hm1, hm2, map_zero, TauCeti.NilpotentBCHGroup.exp_zero, mul_one]
    exact congrArg TauCeti.NilpotentBCHGroup.log hexp_eq
  let supp : OpenNilpotentIdeal k cop.lie → Finset S := fun J ↦ Classical.choose (hopen J)
  have hsupp_zero : ∀ (J : OpenNilpotentIdeal k cop.lie) (s : S),
      s ∉ supp J → J.ideal.mkQ (z s) = 0 :=
    fun J ↦ Classical.choose_spec (hopen J)
  let limMap : (S → k) →ₗ[k] PronilpotentLimit k cop.lie :=
    { toFun := fun v ↦
        ⟨fun J ↦ ∑ s ∈ supp J, v s • J.ideal.mkQ (z s), fun J₁ J₂ hle ↦ by
          have hsum_union : ∀ (A B : Finset S) (hsub : A ⊆ B) (J : OpenNilpotentIdeal k cop.lie),
              (∀ s ∈ B \ A, J.ideal.mkQ (z s) = 0) →
              ∑ s ∈ B, v s • J.ideal.mkQ (z s) = ∑ s ∈ A, v s • J.ideal.mkQ (z s) := by
            intro A B hsub J hzero
            rw [← Finset.sum_sdiff hsub]
            have h0 : ∑ s ∈ B \ A, v s • J.ideal.mkQ (z s) = 0 :=
              Finset.sum_eq_zero fun s hs ↦ by rw [hzero s hs, smul_zero]
            rw [h0, zero_add]
          rw [map_sum]
          have htrans : ∀ s : S,
              OpenNilpotentIdeal.transition hle (J₁.ideal.mkQ (z s)) = J₂.ideal.mkQ (z s) :=
            fun _ ↦ rfl
          simp_rw [map_smul, htrans]
          have h12 : ∀ s ∈ (supp J₁ ∪ supp J₂) \ supp J₁, J₂.ideal.mkQ (z s) = 0 := by
            intro s hs
            have hq1 : J₁.ideal.mkQ (z s) = 0 :=
              hsupp_zero J₁ s (Finset.mem_sdiff.mp hs).2
            rw [← htrans s, hq1, map_zero]
          have h21 : ∀ s ∈ (supp J₁ ∪ supp J₂) \ supp J₂, J₂.ideal.mkQ (z s) = 0 :=
            fun s hs ↦ hsupp_zero J₂ s (Finset.mem_sdiff.mp hs).2
          rw [← hsum_union (supp J₁) (supp J₁ ∪ supp J₂) Finset.subset_union_left J₂ h12,
            hsum_union (supp J₂) (supp J₁ ∪ supp J₂) Finset.subset_union_right J₂ h21]⟩
      map_add' := fun v w ↦ PronilpotentLimit.ext fun J ↦ by
        change ∑ s ∈ supp J, (v s + w s) • J.ideal.mkQ (z s) =
          (∑ s ∈ supp J, v s • J.ideal.mkQ (z s)) + (∑ s ∈ supp J, w s • J.ideal.mkQ (z s))
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ PronilpotentLimit.ext fun J ↦ by
        change ∑ s ∈ supp J, (c * v s) • J.ideal.mkQ (z s) =
          c • ∑ s ∈ supp J, v s • J.ideal.mkQ (z s)
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ mul_smul c (v s) (J.ideal.mkQ (z s)) }
  have hlimMap_cont : Continuous limMap := by
    let _ : ∀ J : OpenNilpotentIdeal k cop.lie, TopologicalSpace (cop.lie ⧸ J.ideal) :=
      fun _ ↦ ⊥
    have _ : ∀ J : OpenNilpotentIdeal k cop.lie, DiscreteTopology (cop.lie ⧸ J.ideal) :=
      fun _ ↦ ⟨rfl⟩
    refine continuous_induced_rng.mpr (continuous_pi fun J ↦ ?_)
    change Continuous fun v : S → k ↦ ∑ s ∈ supp J, v s • J.ideal.mkQ (z s)
    refine Finset.induction_on (supp J) continuous_const fun s S' hs ih ↦ ?_
    rw [show (fun v : S → k ↦ ∑ t ∈ insert s S', v t • J.ideal.mkQ (z t)) =
        fun v : S → k ↦ v s • J.ideal.mkQ (z s) + ∑ t ∈ S', v t • J.ideal.mkQ (z t) from
      funext fun v ↦ Finset.sum_insert hs]
    exact (((continuous_of_discreteTopology (f := fun c : k ↦ c • J.ideal.mkQ (z s))).comp
      (@continuous_apply S (fun _ ↦ k) (fun _ ↦ discreteFieldTopology k) s))).add ih
  have hto : ∀ x : PronilpotentLimit k cop.lie,
      toPronilpotentLimit k cop.lie (cop.isPronilpotent.toLimitHomeomorph.symm x) = x :=
    cop.isPronilpotent.toLimitHomeomorph.apply_symm_apply
  let baseLin : (S → k) →ₗ[k] cop.lie :=
    { toFun := fun v ↦ cop.isPronilpotent.toLimitHomeomorph.symm (limMap v)
      map_add' := fun v w ↦
        cop.isPronilpotent.toLimitHomeomorph.injective (by
          change toPronilpotentLimit k cop.lie _ =
            toPronilpotentLimit k cop.lie _ + toPronilpotentLimit k cop.lie _
          rw [hto, hto, hto, map_add])
      map_smul' := fun c v ↦
        cop.isPronilpotent.toLimitHomeomorph.injective (by
          change toPronilpotentLimit k cop.lie _ =
            c • toPronilpotentLimit k cop.lie _
          rw [hto, hto, map_smul]) }
  have hbaseLin_cont : Continuous baseLin :=
    cop.isPronilpotent.toLimitHomeomorph.symm.continuous.comp hlimMap_cont
  refine
    { baseLin := baseLin
      baseLin_cont := hbaseLin_cont
      baseLin_single := fun [DecidableEq S] s ↦ ?_ }
  refine cop.isPronilpotent.toLimitHomeomorph.injective ?_
  have hbase_to :
      cop.isPronilpotent.toLimitHomeomorph (baseLin (Pi.single s (1 : k))) =
        limMap (Pi.single s (1 : k)) :=
    hto (limMap (Pi.single s (1 : k)))
  rw [hbase_to]
  ext J
  change ∑ t ∈ supp J, (Pi.single s (1 : k) : S → k) t • J.ideal.mkQ (z t) = J.ideal.mkQ (z s)
  by_cases hs : s ∈ supp J
  · rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [Pi.single_eq_of_ne hts])
      (fun h ↦ absurd hs h)]
    simp
  · rw [Finset.sum_eq_zero fun t ht ↦ by
      have hts : t ≠ s := fun h ↦ hs (h ▸ ht)
      simp [Pi.single_eq_of_ne hts]]
    exact (hsupp_zero J s hs).symm

/-- Comultiplication `F_k(S) ⟶ F_k(S) ⨿ F_k(S)` sending
`\exp(e_s) ↦ j₁(\exp(e_s)) j₂(\exp(e_s))`. -/
noncomputable def freeProunipotentComul (k : Type u) [Field k] [CharZero k] (S : Type u) :
    freeProunipotentObj k S ⟶
      prounipotentCoprodObj (freeProunipotentObj k S) (freeProunipotentObj k S) :=
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S → k) := piDiscreteFieldTopology k S
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup (S → k) := piDiscreteField_isTopologicalAddGroup k S
  let d := comulLiftData k S
  let cop := prounipotentCoprodObj (freeProunipotentObj k S) (freeProunipotentObj k S)
  ⟨CompletedFreeLie.lift cop.isPronilpotent d.baseLin d.baseLin_cont,
    CompletedFreeLie.continuous_lift cop.isPronilpotent d.baseLin d.baseLin_cont⟩

/-- Generator identity for `freeProunipotentComul`. -/
theorem freeProunipotentComul_gen (k : Type u) [Field k] [CharZero k]
    {S : Type u} (s : S) :
    (ProunipotentGrpCat.forgetGrp k).map (freeProunipotentComul k S) (freeProunipotentGen k s) =
      (ProunipotentGrpCat.forgetGrp k).map
          (prounipotentCoprodInl (freeProunipotentObj k S) (freeProunipotentObj k S))
          (freeProunipotentGen k s) *
        (ProunipotentGrpCat.forgetGrp k).map
          (prounipotentCoprodInr (freeProunipotentObj k S) (freeProunipotentObj k S))
          (freeProunipotentGen k s) := by
  classical
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S → k) := piDiscreteFieldTopology k S
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup (S → k) := piDiscreteField_isTopologicalAddGroup k S
  let F := freeProunipotentObj k S
  let cop := prounipotentCoprodObj F F
  let inl₁ := prounipotentCoprodInl F F
  let inr₂ := prounipotentCoprodInr F F
  let d := comulLiftData k S
  change ProunipotentExp.map (freeProunipotentComul k S).1 (freeProunipotentComul k S).2
      (ProunipotentExp.exp k F.lie F.isPronilpotent (freeProunipotentLieGen k s)) =
    ProunipotentExp.map inl₁.1 inl₁.2
        (ProunipotentExp.exp k F.lie F.isPronilpotent (freeProunipotentLieGen k s)) *
      ProunipotentExp.map inr₂.1 inr₂.2
        (ProunipotentExp.exp k F.lie F.isPronilpotent (freeProunipotentLieGen k s))
  rw [ProunipotentExp.map_exp _ cop.isPronilpotent,
    ProunipotentExp.map_exp _ cop.isPronilpotent, ProunipotentExp.map_exp _ cop.isPronilpotent]
  have hbase :
      (freeProunipotentComul k S).1 (freeProunipotentLieGen k s) =
        d.baseLin (Pi.single s (1 : k)) := by
    rw [freeProunipotentLieGen_eq_single]
    unfold freeProunipotentComul
    exact CompletedFreeLie.lift_of cop.isPronilpotent d.baseLin d.baseLin_cont (Pi.single s 1)
  rw [hbase, d.baseLin_single s]
  exact (ProunipotentExp.expEquiv k cop.lie cop.isPronilpotent).apply_symm_apply _

/-- Coinverse `F_k(S) ⟶ F_k(S)` sending `\exp(e_s) ↦ (\exp(e_s))⁻¹`. -/
noncomputable def freeProunipotentCoinv (k : Type u) [Field k] (S : Type u) :
    freeProunipotentObj k S ⟶ freeProunipotentObj k S :=
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S → k) := piDiscreteFieldTopology k S
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup (S → k) := piDiscreteField_isTopologicalAddGroup k S
  let negLin : (S → k) →ₗ[k] (S → k) := -LinearMap.id
  have hnegLin : Continuous negLin :=
    @continuous_neg (S → k) (piDiscreteFieldTopology k S) _
      (piDiscreteField_isTopologicalAddGroup k S).toContinuousNeg
  ⟨CompletedFreeLie.map negLin hnegLin, CompletedFreeLie.continuous_map negLin hnegLin⟩

/-- Generator identity for `freeProunipotentCoinv`. -/
theorem freeProunipotentCoinv_gen (k : Type u) [Field k] [CharZero k]
    {S : Type u} (s : S) :
    (ProunipotentGrpCat.forgetGrp k).map (freeProunipotentCoinv k S) (freeProunipotentGen k s) =
      (freeProunipotentGen k s)⁻¹ := by
  classical
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S → k) := piDiscreteFieldTopology k S
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup (S → k) := piDiscreteField_isTopologicalAddGroup k S
  let negLin : (S → k) →ₗ[k] (S → k) := -LinearMap.id
  have hnegLin : Continuous negLin :=
    @continuous_neg (S → k) (piDiscreteFieldTopology k S) _
      (piDiscreteField_isTopologicalAddGroup k S).toContinuousNeg
  change ProunipotentExp.map (freeProunipotentCoinv k S).1 (freeProunipotentCoinv k S).2
      (ProunipotentExp.exp k (freeProunipotentObj k S).lie
        (freeProunipotentObj k S).isPronilpotent (freeProunipotentLieGen k s)) =
    (ProunipotentExp.exp k (freeProunipotentObj k S).lie
      (freeProunipotentObj k S).isPronilpotent (freeProunipotentLieGen k s))⁻¹
  rw [ProunipotentExp.map_exp _ (freeProunipotentObj k S).isPronilpotent]
  have hneg :
      (freeProunipotentCoinv k S).1 (freeProunipotentLieGen k s) =
        -freeProunipotentLieGen k s := by
    rw [freeProunipotentLieGen_eq_single]
    change CompletedFreeLie.map negLin hnegLin (CompletedFreeLie.of k (S → k) (Pi.single s 1)) =
      -CompletedFreeLie.of k (S → k) (Pi.single s 1)
    rw [CompletedFreeLie.map_of negLin hnegLin, LinearMap.neg_apply, LinearMap.id_apply, map_neg]
  rw [hneg]
  exact prounipotentExp_neg k (freeProunipotentObj k S).isPronilpotent (freeProunipotentLieGen k s)

/-- **Section 5 cogroup structure on `F_k(S)`:** comultiplication `g_s ↦ j₁(g_s) j₂(g_s)` and
coinverse `g_s ↦ g_s⁻¹` constructed via the Baker–Campbell–Hausdorff logarithm and universal
continuous extension from `k^S`. -/
noncomputable def freeProunipotentObjCogroup (k : Type u) [Field k] [CharZero k] (S : Type u) :
    FreeObjCogroup (prounipotentResolutionCat.{u} k) S where
  comul := freeProunipotentComul k S
  coinv := freeProunipotentCoinv k S
  comul_gen s := freeProunipotentComul_gen k s
  coinv_gen s := freeProunipotentCoinv_gen k s

/-- Concrete group structure on `Hom_{𝒞_k}(F_k(S), U)` induced by
`freeProunipotentObjCogroup`. -/
@[instance_reducible]
noncomputable def freeProunipotentObjHomGroup (k : Type u) [Field k] [CharZero k]
    (S : Type u) (U : ProunipotentGrpCat.{u} k) :
    Group (freeProunipotentObj k S ⟶ U) :=
  (freeProunipotentObjCogroup k S).homGroup (prounipotentResolutionCat k) U

end ProunipotentCogroup

end Papers.arxiv_2609_21513
