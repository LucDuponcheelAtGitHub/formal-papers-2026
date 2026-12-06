module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijun Wang, "Finite Borel asymptotic
   dimension of bounded-to-one commutative monoid actions", arXiv:2609.17177,
   https://arxiv.org/abs/2609.17177. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17177.AsdimPrelims
public import Papers.arxiv_2609_17177.Cancellation
public import Mathlib.GroupTheory.Torsion

import Mathlib.Tactic.Abel
import TauCeti.RingTheory.GrothendieckRing

/-!
# Removing Torsion and Lattice Reduction

This module formalizes Section 5 (*Removing torsion*) of Ruijun Wang,
*Finite Borel asymptotic dimension of bounded-to-one commutative monoid actions*
(`arXiv:2609.17177`):

1. **Finite translates in generating submonoids** (`exists_add_finset_subset`, Lemma 5.1):
   if $P \subseteq \Gamma$ generates the abelian group $\Gamma$ as a group and
   $F \subseteq \Gamma$ is finite, there exists $b \in P$ with $b + F \subseteq P$.
2. **Torsion reduction** (`torsionFreeQuotient`, `prop_torsion`, Proposition 5.2):
   every bounded-to-one action $P \curvearrowright X$ of a finitely generated cancellative
   commutative monoid $P$ is quasi-isometric to a bounded-to-one action of
   $\overline{P} = \mathrm{im}(P \to P^{\mathrm{gp}} / \mathrm{Tor}(P^{\mathrm{gp}}))$,
   which preserves rank and has torsion-free group completion.
3. **Lattice reduction** (`cor_lattice_reduction`, Corollary 5.3):
   every bounded-to-one action of a finitely generated commutative monoid $M$ of rank $r$ is
   quasi-isometric to a bounded-to-one action of a finitely generated submonoid
   $P \subseteq \mathbb{Z}^r$ generating $\mathbb{Z}^r$ as a group.
-/

@[expose] public section

namespace Papers.arxiv_2609_17177

open scoped ENNReal

universe u

section FiniteTranslates

/-- **Finite translates in generating submonoids** (`lem:translate`): if $P$ is an additive
submonoid of an abelian group $\Gamma$ that generates $\Gamma$ as a group, then for every finite
set $F \subseteq \Gamma$ there exists $b \in P$ such that $b + f \in P$ for all $f \in F$. -/
theorem exists_add_finset_subset {Γ : Type*} [AddCommGroup Γ] {P : AddSubmonoid Γ}
    (hP : AddSubgroup.closure (P : Set Γ) = ⊤) (F : Finset Γ) :
    ∃ b ∈ P, ∀ f ∈ F, b + f ∈ P := by
  classical
  have hex : ∀ x : Γ, ∃ a ∈ P, ∃ c ∈ P, x = a - c := by
    intro x
    have hx : x ∈ AddSubgroup.closure (P : Set Γ) := hP ▸ trivial
    induction hx using AddSubgroup.closure_induction with
    | mem y hy => exact ⟨y, hy, 0, P.zero_mem, (sub_zero y).symm⟩
    | zero => exact ⟨0, P.zero_mem, 0, P.zero_mem, (sub_zero 0).symm⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨a₁, ha₁, c₁, hc₁, rfl⟩ := ihx
      obtain ⟨a₂, ha₂, c₂, hc₂, rfl⟩ := ihy
      exact ⟨a₁ + a₂, P.add_mem ha₁ ha₂, c₁ + c₂, P.add_mem hc₁ hc₂, by abel⟩
    | neg x _ ih =>
      obtain ⟨a, ha, c, hc, rfl⟩ := ih
      exact ⟨c, hc, a, ha, by abel⟩
  let a : Γ → Γ := fun f ↦ Classical.choose (hex f)
  let c : Γ → Γ := fun f ↦ Classical.choose (Classical.choose_spec (hex f)).2
  have ha_mem : ∀ f : Γ, a f ∈ P := fun f ↦ (Classical.choose_spec (hex f)).1
  have hc_mem : ∀ f : Γ, c f ∈ P :=
    fun f ↦ (Classical.choose_spec (Classical.choose_spec (hex f)).2).1
  have hfac : ∀ f : Γ, f = a f - c f :=
    fun f ↦ (Classical.choose_spec (Classical.choose_spec (hex f)).2).2
  refine ⟨∑ f ∈ F, c f, sum_mem fun f _ ↦ hc_mem f, fun f hf ↦ ?_⟩
  have h1 := Finset.add_sum_erase F c hf
  have h2 : f + c f = a f :=
    (congrArg (· + c f) (hfac f)).trans (sub_add_cancel (a f) (c f))
  have hsum : (∑ g ∈ F, c g) + f = a f + ∑ g ∈ F.erase f, c g := by
    calc (∑ g ∈ F, c g) + f
        = (c f + ∑ g ∈ F.erase f, c g) + f := by rw [← h1]
      _ = (f + c f) + ∑ g ∈ F.erase f, c g := by abel
      _ = a f + ∑ g ∈ F.erase f, c g := by rw [h2]
  rw [hsum]
  exact P.add_mem (ha_mem f) (sum_mem fun g _ ↦ hc_mem g)

end FiniteTranslates

section TorsionReduction

/-- The torsion-free quotient monoid
$\overline{P} = \mathrm{im}(P \to P^{\mathrm{gp}} / \mathrm{Tor}(P^{\mathrm{gp}}))$
(Proposition 5.2). -/
def torsionFreeQuotient (P : Type*) [AddCommMonoid P] :
    AddSubmonoid
      (Algebra.GrothendieckAddGroup P ⧸
        AddCommGroup.torsion (Algebra.GrothendieckAddGroup P)) :=
  AddMonoidHom.mrange
    ((QuotientAddGroup.mk'
        (AddCommGroup.torsion (Algebra.GrothendieckAddGroup P))).comp
      (Algebra.GrothendieckAddGroup.of (M := P)))

/-- Definitional characterization of `torsionFreeQuotient`. -/
lemma torsionFreeQuotient_def (P : Type*) [AddCommMonoid P] :
    torsionFreeQuotient P =
      AddMonoidHom.mrange
        ((QuotientAddGroup.mk'
            (AddCommGroup.torsion (Algebra.GrothendieckAddGroup P))).comp
          (Algebra.GrothendieckAddGroup.of (M := P))) :=
  rfl

private lemma addSubmonoid_closure_image_eq_top_of_surj {M N : Type*} [AddCommMonoid M]
    [AddCommMonoid N] [DecidableEq N] (f : M →+ N) (hf : Function.Surjective f) {S : Finset M}
    (hS : AddSubmonoid.closure (S : Set M) = ⊤) :
    AddSubmonoid.closure ((S.image f : Finset N) : Set N) = ⊤ := by
  ext y
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf y
  have hmem_fn : ∀ z : M, z ∈ AddSubmonoid.closure (S : Set M) →
      f z ∈ AddSubmonoid.closure ((S.image f : Finset N) : Set N) := by
    intro z hz
    induction hz using AddSubmonoid.closure_induction with
    | mem s hs =>
      exact AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem f hs))
    | zero =>
      rw [map_zero]
      exact AddSubmonoid.zero_mem _
    | add a b _ _ iha ihb =>
      rw [map_add]
      exact AddSubmonoid.add_mem _ iha ihb
  exact hmem_fn x (hS ▸ trivial)

private lemma grothendieckQuotientTorsion_structure {P : Type*} [AddCommMonoid P]
    (hP : (⊤ : AddSubmonoid P).FG) :
    Finite (AddCommGroup.torsion (Algebra.GrothendieckAddGroup P)) ∧
      Nonempty
        ((Algebra.GrothendieckAddGroup P ⧸
            AddCommGroup.torsion (Algebra.GrothendieckAddGroup P)) ≃+
          (Fin (AddCommMonoid.grothendieckRank P) → ℤ)) := by
  let Γ := Algebra.GrothendieckAddGroup P
  let T := AddCommGroup.torsion Γ
  have : AddGroup.FG Γ := Algebra.GrothendieckAddGroup.fg_of_fg hP
  obtain ⟨T₀, hT₀_fin, ⟨e₀⟩⟩ := AddCommGroup.exists_addEquiv_pi_int_prod_finite Γ
  let e : Γ ≃+ (Fin (AddCommMonoid.grothendieckRank P) → ℤ) × ↥T₀ := e₀
  have hmem_T : ∀ g : Γ, g ∈ T ↔ (e g).1 = 0 := by
    intro g
    constructor
    · intro hg
      obtain ⟨n, hn, hng⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hg
      ext i
      have h1 : (e (n • g)).1 i = 0 := by
        rw [hng, map_zero]
        rfl
      rw [map_nsmul, Prod.smul_fst, Pi.smul_apply, nsmul_eq_mul, mul_eq_zero] at h1
      rcases h1 with hn0 | hi0
      · exact absurd (Nat.cast_eq_zero.mp hn0) (Nat.ne_of_gt hn)
      · exact hi0
    · intro hg1
      obtain ⟨n, hn, hnt⟩ :=
        isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite (e g).2)
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, e.injective ?_⟩
      ext
      · rw [map_nsmul, Prod.smul_fst, hg1, smul_zero, map_zero, Prod.fst_zero]
      · rw [map_nsmul, Prod.smul_snd, hnt, map_zero, Prod.snd_zero]
  let injT : T → T₀ := fun t ↦ (e t.1).2
  have hinjT : Function.Injective injT := by
    intro t₁ t₂ h
    apply Subtype.ext
    apply e.injective
    apply Prod.ext
    · exact ((hmem_T t₁.1).mp t₁.2).trans ((hmem_T t₂.1).mp t₂.2).symm
    · exact h
  have hT_fin : Finite T := Finite.of_injective injT hinjT
  let φ : Γ →+ (Fin (AddCommMonoid.grothendieckRank P) → ℤ) :=
    { toFun := fun g ↦ (e g).1
      map_zero' := by simp
      map_add' := fun g₁ g₂ ↦ by simp }
  have hφ_surj : Function.Surjective φ := by
    intro v
    refine ⟨e.symm (v, 0), ?_⟩
    simp [φ]
  have hφ_ker : φ.ker = T := by
    ext g
    simp [φ, hmem_T]
  have hmap_ker : T.map (AddEquiv.refl Γ).toAddMonoidHom = φ.ker := by
    ext g
    simp [hφ_ker]
  let eQuot : (Γ ⧸ T) ≃+ (Fin (AddCommMonoid.grothendieckRank P) → ℤ) :=
    (QuotientAddGroup.congr T φ.ker (AddEquiv.refl Γ) hmap_ker).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj)
  exact ⟨hT_fin, ⟨eQuot⟩⟩

private noncomputable def grothendieckAddGroupTorsionFreeQuotientEquiv (P : Type*)
    [AddCommMonoid P] :
    Algebra.GrothendieckAddGroup (torsionFreeQuotient P) ≃+
      (Algebra.GrothendieckAddGroup P ⧸
        AddCommGroup.torsion (Algebra.GrothendieckAddGroup P)) := by
  let T := AddCommGroup.torsion (Algebra.GrothendieckAddGroup P)
  let π : P →+ Algebra.GrothendieckAddGroup P ⧸ T :=
    (QuotientAddGroup.mk' T).comp Algebra.GrothendieckAddGroup.of
  let r : P →+ torsionFreeQuotient P := π.mrangeRestrict
  let ιQ : torsionFreeQuotient P →+ Algebra.GrothendieckAddGroup (torsionFreeQuotient P) :=
    Algebra.GrothendieckAddGroup.of
  let ψ₀ : Algebra.GrothendieckAddGroup P →+
      Algebra.GrothendieckAddGroup (torsionFreeQuotient P) :=
    Algebra.GrothendieckAddGroup.lift (ιQ.comp r)
  let toF : Algebra.GrothendieckAddGroup (torsionFreeQuotient P) →+
      Algebra.GrothendieckAddGroup P ⧸ T :=
    Algebra.GrothendieckAddGroup.lift (torsionFreeQuotient P).subtype
  have htoF_inj : Function.Injective toF := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of w
    simp only [toF, map_sub, Algebra.GrothendieckAddGroup.lift_apply_of,
      AddSubmonoid.coe_subtype, sub_eq_zero, Subtype.coe_inj] at hw
    rw [hw, sub_self]
  have hT : T ≤ ψ₀.ker := by
    intro g hg
    rw [AddMonoidHom.mem_ker]
    obtain ⟨n, hn, hng⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hg
    apply htoF_inj
    rw [map_zero]
    have hn_eq : n • toF (ψ₀ g) = 0 := by
      rw [← map_nsmul, ← map_nsmul, hng, map_zero, map_zero]
    exact nsmul_right_injective (Nat.ne_of_gt hn) (hn_eq.trans (nsmul_zero n).symm)
  let invF : (Algebra.GrothendieckAddGroup P ⧸ T) →+
      Algebra.GrothendieckAddGroup (torsionFreeQuotient P) :=
    QuotientAddGroup.lift T ψ₀ hT
  refine
    { toFun := toF
      invFun := invF
      left_inv := fun w ↦ by
        have hcomp : invF.comp toF = AddMonoidHom.id _ := by
          apply Algebra.GrothendieckAddGroup.lift.symm.injective
          ext y
          obtain ⟨a, ha⟩ := y.2
          have hy : y = r a := Subtype.ext ha.symm
          rw [hy]
          change invF (toF (ιQ (r a))) = ιQ (r a)
          dsimp only [toF, invF]
          rw [Algebra.GrothendieckAddGroup.lift_apply_of]
          change QuotientAddGroup.lift T ψ₀ hT
            (QuotientAddGroup.mk' T (Algebra.GrothendieckAddGroup.of a)) = ιQ (r a)
          rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk']
          dsimp only [ψ₀]
          rw [Algebra.GrothendieckAddGroup.lift_apply_of]
          rfl
        exact DFunLike.congr_fun hcomp w
      right_inv := fun z ↦ by
        obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective T z
        have hcomp2 : (toF.comp ψ₀) = AddMonoidHom.comp (QuotientAddGroup.mk' T)
            (AddMonoidHom.id _) := by
          apply Algebra.GrothendieckAddGroup.lift.symm.injective
          ext a
          change toF (ψ₀ (Algebra.GrothendieckAddGroup.of a)) =
            QuotientAddGroup.mk' T (Algebra.GrothendieckAddGroup.of a)
          dsimp only [toF, ψ₀]
          rw [Algebra.GrothendieckAddGroup.lift_apply_of, AddMonoidHom.comp_apply,
            Algebra.GrothendieckAddGroup.lift_apply_of]
          rfl
        exact DFunLike.congr_fun hcomp2 g
      map_add' := toF.map_add }

private def TorsionEdge {P X : Type*} [AddCommMonoid P] [AddAction P X] {T : Type*} [Zero T]
    (bt : T → P) (x y : X) : Prop :=
  ∃ (z : X) (t : T), x = (bt 0) +ᵥ z ∧ y = (bt t) +ᵥ z

private def torsionSetoid {P X : Type*} [AddCommMonoid P] [AddAction P X] {T : Type*} [Zero T]
    (bt : T → P) : Setoid X :=
  ⟨Relation.EqvGen (TorsionEdge bt), Relation.EqvGen.is_equivalence _⟩

private lemma torsionSetoid_invariant {P X : Type*} [AddCommMonoid P] [AddAction P X]
    {T : Type*} [Zero T] (bt : T → P) (p : P) {x y : X}
    (hxy : torsionSetoid bt x y) : torsionSetoid bt (p +ᵥ x) (p +ᵥ y) := by
  change Relation.EqvGen (TorsionEdge bt) (p +ᵥ x) (p +ᵥ y)
  induction hxy with
  | rel x y h =>
    obtain ⟨z, t, rfl, rfl⟩ := h
    refine Relation.EqvGen.rel _ _ ⟨p +ᵥ z, t, ?_, ?_⟩
    · rw [← add_vadd, add_comm p (bt 0), add_vadd]
    · rw [← add_vadd, add_comm p (bt t), add_vadd]
  | refl x => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

private lemma torsionSetoid_chain_identity {P X : Type*} [AddCommMonoid P] [AddAction P X]
    {T : Type*} [AddCommGroup T] {b : P} {bt : T → P}
    (hbt : ∀ t u : T, b + bt u = bt t + bt (u - t)) {x y : X}
    (hxy : torsionSetoid bt x y) :
    ∃ t : T, ∀ u : T, (bt u) +ᵥ x = (bt (u - t)) +ᵥ y := by
  change Relation.EqvGen (TorsionEdge bt) x y at hxy
  induction hxy with
  | rel x y h =>
    obtain ⟨z, t, rfl, rfl⟩ := h
    refine ⟨t, fun u ↦ ?_⟩
    have h0 : b + bt u = bt 0 + bt u := by simpa using hbt 0 u
    calc (bt u) +ᵥ ((bt 0) +ᵥ z)
        = (bt u + bt 0) +ᵥ z := (add_vadd (bt u) (bt 0) z).symm
      _ = (bt 0 + bt u) +ᵥ z := by rw [add_comm]
      _ = (b + bt u) +ᵥ z := by rw [← h0]
      _ = (bt t + bt (u - t)) +ᵥ z := by rw [hbt t u]
      _ = (bt (u - t) + bt t) +ᵥ z := by rw [add_comm]
      _ = (bt (u - t)) +ᵥ ((bt t) +ᵥ z) := add_vadd (bt (u - t)) (bt t) z
  | refl x =>
    exact ⟨0, fun u ↦ by simp⟩
  | symm x y _ ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨-t, fun u ↦ ?_⟩
    have h1 := ht (u + t)
    have hsub : u + t - t = u := add_sub_cancel_right u t
    rw [hsub] at h1
    rw [sub_neg_eq_add]
    exact h1.symm
  | trans x y z _ _ ih₁ ih₂ =>
    obtain ⟨t₁, ht₁⟩ := ih₁
    obtain ⟨t₂, ht₂⟩ := ih₂
    refine ⟨t₁ + t₂, fun u ↦ ?_⟩
    rw [ht₁ u, ht₂ (u - t₁), sub_sub]

/-- **Torsion reduction** (`prop:torsion`): let $P$ be a finitely generated cancellative
commutative monoid. Every bounded-to-one action $P \curvearrowright X$ is quasi-isometric to a
bounded-to-one action of
$\overline{P} = \mathrm{im}(P \to P^{\mathrm{gp}} / \mathrm{Tor}(P^{\mathrm{gp}}))$.
Moreover, $\overline{P}$ is finitely generated, cancellative, has the same Grothendieck rank as
$P$, and has torsion-free group completion. -/
theorem prop_torsion {P : Type*} {X : Type u} [AddCommMonoid P] [IsCancelAdd P]
    (hP : (⊤ : AddSubmonoid P).FG) [AddAction P X] (hAct : IsBoundedToOneAction P X) :
    ∃ (Y : Type u) (instY : AddAction (torsionFreeQuotient P) Y),
      @IsBoundedToOneAction (torsionFreeQuotient P) _ Y instY ∧
      (⊤ : AddSubmonoid (torsionFreeQuotient P)).FG ∧
      IsCancelAdd (torsionFreeQuotient P) ∧
      AddCommMonoid.grothendieckRank (torsionFreeQuotient P) =
        AddCommMonoid.grothendieckRank P ∧
      IsAddTorsionFree (Algebra.GrothendieckAddGroup (torsionFreeQuotient P)) ∧
      ∀ (S_P : Finset P) (S_Q : Finset (torsionFreeQuotient P)),
        AddSubmonoid.closure (S_P : Set P) = ⊤ →
        AddSubmonoid.closure (S_Q : Set (torsionFreeQuotient P)) = ⊤ →
        @IsQuasiIsometric X Y
          (schreierEMetricSpace S_P X)
          (@schreierEMetricSpace (torsionFreeQuotient P) _ S_Q Y instY) := by
  classical
  let Γ := Algebra.GrothendieckAddGroup P
  let T := AddCommGroup.torsion Γ
  let ι : P →+ Γ := Algebra.GrothendieckAddGroup.of
  obtain ⟨hT_fin, ⟨eQuot⟩⟩ := grothendieckQuotientTorsion_structure hP
  let : Fintype T := Fintype.ofFinite T
  let P_Γ : AddSubmonoid Γ := AddMonoidHom.mrange ι
  have hP_Γ_gen : AddSubgroup.closure (P_Γ : Set Γ) = ⊤ := by
    have hrange : (P_Γ : Set Γ) = Set.range ι := by
      ext g
      simp [P_Γ]
    rw [hrange]
    exact Algebra.GrothendieckAddGroup.closure_range_of
  obtain ⟨b_Γ, hb_Γ, htrans⟩ :=
    exists_add_finset_subset hP_Γ_gen (Finset.univ.image (Subtype.val : T → Γ))
  let b : P := Classical.choose hb_Γ
  have hb_spec : ι b = b_Γ := Classical.choose_spec hb_Γ
  have hbt_ex : ∀ t : T, ∃ p : P, ι p = ι b + (t : Γ) := by
    intro t
    have ht_mem : b_Γ + (t : Γ) ∈ P_Γ :=
      htrans (t : Γ) (Finset.mem_image_of_mem _ (Finset.mem_univ t))
    rw [← hb_spec] at ht_mem
    exact ht_mem
  let bt : T → P := fun t ↦ Classical.choose (hbt_ex t)
  have hbt_spec : ∀ t : T, ι (bt t) = ι b + (t : Γ) := fun t ↦ Classical.choose_spec (hbt_ex t)
  have hbt0 : bt 0 = b := by
    apply Algebra.GrothendieckAddGroup.of_injective
    change ι (bt 0) = ι b
    rw [hbt_spec 0]
    simp
  have hbt_id : ∀ t u : T, b + bt u = bt t + bt (u - t) := by
    intro t u
    apply Algebra.GrothendieckAddGroup.of_injective
    change ι (b + bt u) = ι (bt t + bt (u - t))
    simp only [map_add, hbt_spec, AddSubgroup.coe_sub]
    abel
  let E : Setoid X := torsionSetoid bt
  have hInvE : ∀ (p : P) {x y : X}, E x y → E (p +ᵥ x) (p +ᵥ y) :=
    fun p {_ _} hxy ↦ torsionSetoid_invariant bt p hxy
  let instZ : AddAction P (Quotient E) := quotientAddAction E hInvE
  have hchain : ∀ {x y : X}, E x y → ∃ t : T, (bt 0) +ᵥ x = (bt t) +ᵥ y := by
    intro x y hxy
    obtain ⟨t, ht⟩ := torsionSetoid_chain_identity hbt_id hxy
    refine ⟨-t, ?_⟩
    have h0 := ht 0
    simpa using h0
  let k : T → ℕ := fun t ↦ Classical.choose (hAct (bt t))
  have hk : ∀ t : T, Function.IsBoundedToOne (k t) (fun x : X ↦ (bt t) +ᵥ x) :=
    fun t ↦ Classical.choose_spec (hAct (bt t))
  let C : ℕ := ∑ t : T, k t
  have hCardE : ∀ x : X, {y : X | E x y}.encard ≤ (C : ℕ∞) := by
    intro x
    have hsub : {y : X | E x y} ⊆
        ⋃ t : T, (fun y : X ↦ (bt t) +ᵥ y) ⁻¹' {(bt 0) +ᵥ x} := by
      intro y hy
      obtain ⟨t, ht⟩ := hchain hy
      exact Set.mem_iUnion.mpr ⟨t, ht.symm⟩
    have hunion :
        (⋃ t : T, (fun y : X ↦ (bt t) +ᵥ y) ⁻¹' {(bt 0) +ᵥ x}).encard ≤
          ∑ t : T, ((fun y : X ↦ (bt t) +ᵥ y) ⁻¹' {(bt 0) +ᵥ x}).encard := by
      have hind : ∀ (F : Finset T),
          (⋃ t ∈ F, (fun y : X ↦ (bt t) +ᵥ y) ⁻¹' {(bt 0) +ᵥ x}).encard ≤
            ∑ t ∈ F, ((fun y : X ↦ (bt t) +ᵥ y) ⁻¹' {(bt 0) +ᵥ x}).encard := by
        intro F
        induction F using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
          exact le_trans (Set.encard_union_le _ _) (add_le_add le_rfl ih)
      simpa using hind Finset.univ
    calc {y : X | E x y}.encard
        ≤ (⋃ t : T, (fun y : X ↦ (bt t) +ᵥ y) ⁻¹' {(bt 0) +ᵥ x}).encard :=
          Set.encard_mono hsub
      _ ≤ ∑ t : T, ((fun y : X ↦ (bt t) +ᵥ y) ⁻¹' {(bt 0) +ᵥ x}).encard := hunion
      _ ≤ ∑ t : T, (k t : ℕ∞) := Finset.sum_le_sum fun t _ ↦ hk t ((bt 0) +ᵥ x)
      _ = (C : ℕ∞) := (Nat.cast_sum _ _).symm
  have hbddZ : @IsBoundedToOneAction P _ (Quotient E) instZ :=
    IsBoundedToOneAction.quotient hAct E hInvE hCardE
  let Y : Set (Quotient E) :=
    (fun z : Quotient E ↦ @VAdd.vadd P (Quotient E) instZ.toVAdd b z) '' Set.univ
  have hInvY : ∀ (p : P) {y : Quotient E}, y ∈ Y →
      @VAdd.vadd P (Quotient E) instZ.toVAdd p y ∈ Y :=
    @vaddImage_invariant P (Quotient E) _ instZ Set.univ (fun _ {_} _ ↦ trivial) b
  let instYP : AddAction P Y := @subtypeAddAction P (Quotient E) _ instZ Y hInvY
  have hbddYP : @IsBoundedToOneAction P _ Y instYP :=
    @IsBoundedToOneAction.subtype P (Quotient E) _ instZ hbddZ Y hInvY
  let π : P →+ Γ ⧸ T := (QuotientAddGroup.mk' T).comp ι
  have hfactor : ∀ {p q : P}, π p = π q → ∀ y : Y,
      @VAdd.vadd P Y instYP.toVAdd p y = @VAdd.vadd P Y instYP.toVAdd q y := by
    intro p q hpq y
    obtain ⟨z, _, hz⟩ := y.2
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    have hdiff_mem : ι p - ι q ∈ T := by
      change QuotientAddGroup.mk (ι p) = QuotientAddGroup.mk (ι q) at hpq
      rw [QuotientAddGroup.eq, neg_add_eq_sub, ← neg_sub] at hpq
      exact (AddSubgroup.neg_mem_iff T).mp hpq
    let t : T := ⟨ι p - ι q, hdiff_mem⟩
    have hmon : p + b = bt t + q := by
      apply Algebra.GrothendieckAddGroup.of_injective
      change ι (p + b) = ι (bt t + q)
      simp only [map_add, hbt_spec, t]
      abel
    apply Subtype.ext
    have hy : (y : Quotient E) =
        @VAdd.vadd P (Quotient E) instZ.toVAdd b (Quotient.mk E x) := hz.symm
    change @VAdd.vadd P (Quotient E) instZ.toVAdd p (y : Quotient E) =
      @VAdd.vadd P (Quotient E) instZ.toVAdd q (y : Quotient E)
    rw [hy]
    change Quotient.mk E (p +ᵥ (b +ᵥ x)) = Quotient.mk E (q +ᵥ (b +ᵥ x))
    rw [← add_vadd, ← add_vadd, hmon, add_comm q b, ← hbt0, add_vadd, add_vadd]
    exact Quotient.sound (Relation.EqvGen.symm _ _
      (Relation.EqvGen.rel _ _ ⟨q +ᵥ x, t, rfl, rfl⟩))
  let instYQ : AddAction (torsionFreeQuotient P) Y :=
    { vadd := fun r y ↦ @VAdd.vadd P Y instYP.toVAdd (Classical.choose r.2) y
      zero_vadd := fun y ↦ by
        have h0 : π (Classical.choose (0 : torsionFreeQuotient P).2) = π 0 :=
          (Classical.choose_spec (0 : torsionFreeQuotient P).2).trans (map_zero π).symm
        exact (hfactor h0 y).trans (instYP.zero_vadd y)
      add_vadd := fun r₁ r₂ y ↦ by
        have hadd : π (Classical.choose (r₁ + r₂).2) =
            π (Classical.choose r₁.2 + Classical.choose r₂.2) := by
          rw [Classical.choose_spec (r₁ + r₂).2, map_add, Classical.choose_spec r₁.2,
            Classical.choose_spec r₂.2]
          rfl
        exact (hfactor hadd y).trans (instYP.add_vadd _ _ y) }
  have hvadd_compat : ∀ (p : P) (y : Y),
      @VAdd.vadd (torsionFreeQuotient P) Y instYQ.toVAdd (π.mrangeRestrict p) y =
        @VAdd.vadd P Y instYP.toVAdd p y := by
    intro p y
    have hp : π (Classical.choose (π.mrangeRestrict p).2) = π p :=
      Classical.choose_spec (π.mrangeRestrict p).2
    exact hfactor hp y
  have hbddYQ : @IsBoundedToOneAction (torsionFreeQuotient P) _ Y instYQ := by
    intro r
    exact hbddYP (Classical.choose r.2)
  have hFG_Q : (⊤ : AddSubmonoid (torsionFreeQuotient P)).FG := by
    obtain ⟨S, hS⟩ := AddSubmonoid.isAddFG_iff.mp hP
    exact AddSubmonoid.isAddFG_iff.mpr
      ⟨S.image π.mrangeRestrict,
        addSubmonoid_closure_image_eq_top_of_surj π.mrangeRestrict
          (AddMonoidHom.mrangeRestrict_surjective _) hS⟩
  let eGp : Algebra.GrothendieckAddGroup (torsionFreeQuotient P) ≃+
      (Fin (AddCommMonoid.grothendieckRank P) → ℤ) :=
    (grothendieckAddGroupTorsionFreeQuotientEquiv P).trans eQuot
  have hrank :
      AddCommMonoid.grothendieckRank (torsionFreeQuotient P) =
        AddCommMonoid.grothendieckRank P := by
    rw [AddCommMonoid.grothendieckRank_def, AddCommGroup.ratRank_congr eGp,
      AddCommGroup.ratRank_pi_int]
  have htf : IsAddTorsionFree (Algebra.GrothendieckAddGroup (torsionFreeQuotient P)) := by
    refine IsAddTorsionFree.of_not_isOfFinAddOrder fun x hx0 hxfin ↦ hx0 ?_
    obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hxfin
    apply eGp.injective
    ext i
    have hnsmul : eGp (n • x) = n • eGp x := eGp.toAddMonoidHom.map_nsmul n x
    have h1 : eGp (n • x) i = 0 := by
      rw [hnx, eGp.map_zero]
      rfl
    rw [hnsmul, Pi.smul_apply, nsmul_eq_mul, mul_eq_zero] at h1
    rcases h1 with hn0 | hi0
    · exact absurd (Nat.cast_eq_zero.mp hn0) (Nat.ne_of_gt hn)
    · rw [hi0, eGp.map_zero]
      rfl
  refine ⟨↥Y, instYQ, hbddYQ, hFG_Q, inferInstance, hrank, htf, fun S_P S_Q hS_P hS_Q ↦ ?_⟩
  let D : ℕ := finWordLength S_P (bt 0) + Finset.univ.sup (fun t : T ↦ finWordLength S_P (bt t))
  have hDiamE : ∀ x y : X, E x y → (schreierGraph S_P X).edist x y ≤ (D : ℕ∞) := by
    intro x y hxy
    obtain ⟨t, ht⟩ := hchain hxy
    have h0_mem : bt 0 ∈ AddSubmonoid.closure (S_P : Set P) := hS_P ▸ trivial
    have ht_mem : bt t ∈ AddSubmonoid.closure (S_P : Set P) := hS_P ▸ trivial
    have hsup : (finWordLength S_P (bt t) : ℕ∞) ≤
        ((Finset.univ.sup (fun u : T ↦ finWordLength S_P (bt u)) : ℕ) : ℕ∞) :=
      Nat.cast_le.mpr (Finset.le_sup (f := fun u : T ↦ finWordLength S_P (bt u))
        (Finset.mem_univ t))
    have hle : (schreierGraph S_P X).edist x y ≤ wordLength S_P (bt 0) + wordLength S_P (bt t) := by
      rw [schreierGraph_edist_eq_iInf_wordLength]
      exact sInf_le ⟨bt 0, bt t, ht, rfl⟩
    calc (schreierGraph S_P X).edist x y
        ≤ wordLength S_P (bt 0) + wordLength S_P (bt t) := hle
      _ = (finWordLength S_P (bt 0) : ℕ∞) + (finWordLength S_P (bt t) : ℕ∞) := by
          rw [coe_finWordLength_of_mem_closure h0_mem, coe_finWordLength_of_mem_closure ht_mem]
      _ ≤ (finWordLength S_P (bt 0) : ℕ∞) +
            ((Finset.univ.sup (fun u : T ↦ finWordLength S_P (bt u)) : ℕ) : ℕ∞) :=
          add_le_add le_rfl hsup
      _ = (D : ℕ∞) := (Nat.cast_add _ _).symm
  let instX : PseudoEMetricSpace X := schreierEMetricSpace S_P X
  let instZMet : PseudoEMetricSpace (Quotient E) := @schreierEMetricSpace P _ S_P (Quotient E) instZ
  let instYPMet : PseudoEMetricSpace Y := @schreierEMetricSpace P _ S_P Y instYP
  let instYQMet : PseudoEMetricSpace Y :=
    @schreierEMetricSpace (torsionFreeQuotient P) _ S_Q Y instYQ
  have hqi₁ : @IsQuasiIsometric X (Quotient E) instX instZMet :=
    isEMetricQuasiIsometric_quotient S_P E hInvE hDiamE
  have hqi₂ : @IsQuasiIsometric (Quotient E) Y instZMet instYPMet := by
    have hb_mem : b ∈ AddSubmonoid.closure (S_P : Set P) := hS_P ▸ trivial
    have hqi₂' : @IsQuasiIsometric Y (Quotient E) instYPMet instZMet := by
      refine ⟨1, 0, (finWordLength S_P b : NNReal), (Subtype.val : Y → Quotient E), ?_⟩
      refine ⟨⟨le_rfl, ?_⟩, ?_⟩
      · intro y₁ y₂
        have hdist :
            @edist (Quotient E) instZMet.toEDist y₁.1 y₂.1 =
              @edist Y instYPMet.toEDist y₁ y₂ := by
          change ((@schreierGraph P _ S_P (Quotient E) instZ).edist y₁.1 y₂.1).toENNReal =
            ((@schreierGraph P _ S_P Y instYP).edist y₁ y₂).toENNReal
          rw [schreierGraph_edist_subtype_eq S_P Y hInvY y₁.2 y₂.2]
        rw [hdist]
        simp
      · intro z
        refine ⟨⟨@VAdd.vadd P (Quotient E) instZ.toVAdd b z, ⟨z, trivial, rfl⟩⟩, ?_⟩
        change ((@schreierGraph P _ S_P (Quotient E) instZ).edist
          (@VAdd.vadd P (Quotient E) instZ.toVAdd b z) z).toENNReal ≤
          ((finWordLength S_P b : NNReal) : ℝ≥0∞)
        rw [SimpleGraph.edist_comm]
        have hle :
            (@schreierGraph P _ S_P (Quotient E) instZ).edist z
              (@VAdd.vadd P (Quotient E) instZ.toVAdd b z) ≤
              (finWordLength S_P b : ℕ∞) := by
          rw [coe_finWordLength_of_mem_closure hb_mem]
          exact @schreierGraph_edist_vadd_le_wordLength P (Quotient E) _ instZ S_P b z
        simpa using ENat.toENNReal_mono hle
    exact @IsQuasiIsometric.symm Y (Quotient E) instYPMet instZMet hqi₂'
  have hqi₃ : @IsQuasiIsometric Y Y instYPMet instYQMet := by
    let S_Q' : Finset (torsionFreeQuotient P) := S_P.image π.mrangeRestrict
    have hS_Q' : AddSubmonoid.closure (S_Q' : Set (torsionFreeQuotient P)) = ⊤ :=
      addSubmonoid_closure_image_eq_top_of_surj π.mrangeRestrict
        (AddMonoidHom.mrangeRestrict_surjective _) hS_P
    have hgraph :
        @schreierGraph (torsionFreeQuotient P) _ S_Q' Y instYQ =
          @schreierGraph P _ S_P Y instYP := by
      ext y₁ y₂
      simp only [schreierGraph_adj]
      refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
      · rintro ⟨r, hr, hstep⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
        change @VAdd.vadd (torsionFreeQuotient P) Y instYQ.toVAdd (π.mrangeRestrict a) y₁ = y₂ ∨
          @VAdd.vadd (torsionFreeQuotient P) Y instYQ.toVAdd (π.mrangeRestrict a) y₂ = y₁ at hstep
        rw [hvadd_compat a y₁, hvadd_compat a y₂] at hstep
        exact ⟨a, ha, hstep⟩
      · rintro ⟨a, ha, hstep⟩
        refine ⟨π.mrangeRestrict a, Finset.mem_image.mpr ⟨a, ha, rfl⟩, ?_⟩
        change @VAdd.vadd (torsionFreeQuotient P) Y instYQ.toVAdd (π.mrangeRestrict a) y₁ = y₂ ∨
          @VAdd.vadd (torsionFreeQuotient P) Y instYQ.toVAdd (π.mrangeRestrict a) y₂ = y₁
        rwa [hvadd_compat a y₁, hvadd_compat a y₂]
    have hmet_eq :
        @schreierEMetricSpace (torsionFreeQuotient P) _ S_Q' Y instYQ = instYPMet := by
      ext y₁ y₂
      change ((@schreierGraph (torsionFreeQuotient P) _ S_Q' Y instYQ).edist y₁ y₂).toENNReal =
        ((@schreierGraph P _ S_P Y instYP).edist y₁ y₂).toENNReal
      rw [hgraph]
    rw [← hmet_eq]
    exact @id_isEMetricQuasiIsometric_schreier (torsionFreeQuotient P) Y _
      instYQ S_Q' S_Q hS_Q' hS_Q
  exact @IsQuasiIsometric.trans X (Quotient E) Y instX instZMet instYQMet hqi₁
    (@IsQuasiIsometric.trans (Quotient E) Y Y instZMet instYPMet instYQMet hqi₂ hqi₃)

end TorsionReduction

section LatticeReduction

/-- **Lattice reduction** (`cor:lattice-reduction`): every bounded-to-one action of a finitely
generated commutative monoid $M$ of rank $r = \mathrm{rank}(M)$ is quasi-isometric to a
bounded-to-one action of a finitely generated submonoid $P \subseteq \mathbb{Z}^r$ that generates
$\mathbb{Z}^r$ as a group. -/
theorem cor_lattice_reduction {M : Type*} {X : Type u} [AddCommMonoid M] [AddAction M X]
    (hM : (⊤ : AddSubmonoid M).FG) (hAct : IsBoundedToOneAction M X) :
    ∃ (P : AddSubmonoid (Fin (AddCommMonoid.grothendieckRank M) → ℤ))
      (Y : Type u) (instY : AddAction P Y),
      (⊤ : AddSubmonoid P).FG ∧
      AddSubgroup.closure (P : Set (Fin (AddCommMonoid.grothendieckRank M) → ℤ)) = ⊤ ∧
      @IsBoundedToOneAction P _ Y instY ∧
      ∀ (S_M : Finset M) (S_P : Finset P),
        AddSubmonoid.closure (S_M : Set M) = ⊤ →
        AddSubmonoid.closure (S_P : Set P) = ⊤ →
        @IsQuasiIsometric X Y
          (schreierEMetricSpace S_M X)
          (@schreierEMetricSpace P _ S_P Y instY) := by
  classical
  obtain ⟨Y₁, instY₁, hbdd₁, hFG_Q, hCancel_Q, hrank_Q, hqi₁⟩ := cor_cancellation hM hAct
  let Q := cancellativeQuotient M
  obtain ⟨Y₂, instY₂, hbdd₂, hFG_Qbar, _, _, _, hqi₂⟩ :=
    @prop_torsion Q Y₁ _ hCancel_Q hFG_Q instY₁ hbdd₁
  let Qbar := torsionFreeQuotient Q
  obtain ⟨_, ⟨eQuot⟩⟩ := grothendieckQuotientTorsion_structure hFG_Q
  let eGp₀ : Algebra.GrothendieckAddGroup Qbar ≃+ (Fin (AddCommMonoid.grothendieckRank Q) → ℤ) :=
    (grothendieckAddGroupTorsionFreeQuotientEquiv Q).trans eQuot
  let eGp : Algebra.GrothendieckAddGroup Qbar ≃+ (Fin (AddCommMonoid.grothendieckRank M) → ℤ) :=
    hrank_Q ▸ eGp₀
  let φ : Qbar →+ (Fin (AddCommMonoid.grothendieckRank M) → ℤ) :=
    eGp.toAddMonoidHom.comp (Algebra.GrothendieckAddGroup.of (M := Qbar))
  have hφ_inj : Function.Injective φ :=
    eGp.injective.comp Algebra.GrothendieckAddGroup.of_injective
  let P : AddSubmonoid (Fin (AddCommMonoid.grothendieckRank M) → ℤ) := AddMonoidHom.mrange φ
  let eP : Qbar ≃+ P :=
    AddEquiv.ofBijective φ.mrangeRestrict
      ⟨fun a b h ↦ hφ_inj (Subtype.ext_iff.mp h), φ.mrangeRestrict_surjective⟩
  have hFG_P : (⊤ : AddSubmonoid P).FG := by
    obtain ⟨S, hS⟩ := AddSubmonoid.isAddFG_iff.mp hFG_Qbar
    exact AddSubmonoid.isAddFG_iff.mpr
      ⟨S.image eP.toAddMonoidHom,
        addSubmonoid_closure_image_eq_top_of_surj eP.toAddMonoidHom eP.surjective hS⟩
  have hgen_P : AddSubgroup.closure (P : Set (Fin (AddCommMonoid.grothendieckRank M) → ℤ)) = ⊤ := by
    ext v
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨g, rfl⟩ := eGp.surjective v
    have hmem_fn : ∀ w : Algebra.GrothendieckAddGroup Qbar,
        w ∈ AddSubgroup.closure (Set.range (Algebra.GrothendieckAddGroup.of (M := Qbar))) →
          eGp w ∈ AddSubgroup.closure (P : Set (Fin (AddCommMonoid.grothendieckRank M) → ℤ)) := by
      intro w hw
      induction hw using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨q, rfl⟩ := hx
        exact AddSubgroup.subset_closure ⟨q, rfl⟩
      | zero =>
        rw [eGp.map_zero]
        exact AddSubgroup.zero_mem _
      | add a b _ _ iha ihb =>
        rw [eGp.map_add]
        exact AddSubgroup.add_mem _ iha ihb
      | neg a _ iha =>
        rw [eGp.map_neg]
        exact AddSubgroup.neg_mem _ iha
    have hg :
        g ∈ AddSubgroup.closure (Set.range (Algebra.GrothendieckAddGroup.of (M := Qbar))) := by
      rw [Algebra.GrothendieckAddGroup.closure_range_of]
      trivial
    exact hmem_fn g hg
  let instY : AddAction P Y₂ :=
    { vadd := fun p y ↦ @VAdd.vadd Qbar Y₂ instY₂.toVAdd (eP.symm p) y
      zero_vadd := fun y ↦ by
        change @VAdd.vadd Qbar Y₂ instY₂.toVAdd (eP.symm 0) y = y
        rw [map_zero]
        exact instY₂.zero_vadd y
      add_vadd := fun p₁ p₂ y ↦ by
        change @VAdd.vadd Qbar Y₂ instY₂.toVAdd (eP.symm (p₁ + p₂)) y =
          @VAdd.vadd Qbar Y₂ instY₂.toVAdd (eP.symm p₁)
            (@VAdd.vadd Qbar Y₂ instY₂.toVAdd (eP.symm p₂) y)
        rw [map_add]
        exact instY₂.add_vadd (eP.symm p₁) (eP.symm p₂) y }
  have hbddY : @IsBoundedToOneAction P _ Y₂ instY := fun p ↦ hbdd₂ (eP.symm p)
  refine ⟨P, Y₂, instY, hFG_P, hgen_P, hbddY, fun S_M S_P hS_M hS_P ↦ ?_⟩
  obtain ⟨S_Q, hS_Q⟩ := AddSubmonoid.isAddFG_iff.mp hFG_Q
  obtain ⟨S_Qbar, hS_Qbar⟩ := AddSubmonoid.isAddFG_iff.mp hFG_Qbar
  have hqi_12 : @IsQuasiIsometric X Y₂
      (schreierEMetricSpace S_M X)
      (@schreierEMetricSpace Qbar _ S_Qbar Y₂ instY₂) :=
    @IsQuasiIsometric.trans X Y₁ Y₂
      (schreierEMetricSpace S_M X)
      (@schreierEMetricSpace Q _ S_Q Y₁ instY₁)
      (@schreierEMetricSpace Qbar _ S_Qbar Y₂ instY₂)
      (hqi₁ S_M S_Q hS_M hS_Q) (hqi₂ S_Q S_Qbar hS_Q hS_Qbar)
  have hqi_23 : @IsQuasiIsometric Y₂ Y₂
      (@schreierEMetricSpace Qbar _ S_Qbar Y₂ instY₂)
      (@schreierEMetricSpace P _ S_P Y₂ instY) := by
    let S_P' : Finset P := S_Qbar.image eP
    have hS_P' : AddSubmonoid.closure (S_P' : Set P) = ⊤ :=
      addSubmonoid_closure_image_eq_top_of_surj eP.toAddMonoidHom eP.surjective hS_Qbar
    have hgraph :
        @schreierGraph P _ S_P' Y₂ instY = @schreierGraph Qbar _ S_Qbar Y₂ instY₂ := by
      ext y₁ y₂
      simp only [schreierGraph_adj, S_P', Finset.mem_image]
      refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, hstep⟩
        have hv1 : eP q +ᵥ y₁ = q +ᵥ y₁ := by
          change @VAdd.vadd Qbar Y₂ instY₂.toVAdd (eP.symm (eP q)) y₁ = _
          rw [eP.symm_apply_apply]
          rfl
        have hv2 : eP q +ᵥ y₂ = q +ᵥ y₂ := by
          change @VAdd.vadd Qbar Y₂ instY₂.toVAdd (eP.symm (eP q)) y₂ = _
          rw [eP.symm_apply_apply]
          rfl
        rw [hv1, hv2] at hstep
        exact ⟨q, hq, hstep⟩
      · rintro ⟨q, hq, hstep⟩
        have hv1 : eP q +ᵥ y₁ = q +ᵥ y₁ := by
          change @VAdd.vadd Qbar Y₂ instY₂.toVAdd (eP.symm (eP q)) y₁ = _
          rw [eP.symm_apply_apply]
          rfl
        have hv2 : eP q +ᵥ y₂ = q +ᵥ y₂ := by
          change @VAdd.vadd Qbar Y₂ instY₂.toVAdd (eP.symm (eP q)) y₂ = _
          rw [eP.symm_apply_apply]
          rfl
        refine ⟨eP q, ⟨q, hq, rfl⟩, ?_⟩
        rwa [hv1, hv2]
    have hmet_eq :
        @schreierEMetricSpace P _ S_P' Y₂ instY =
          @schreierEMetricSpace Qbar _ S_Qbar Y₂ instY₂ := by
      ext y₁ y₂
      change ((@schreierGraph P _ S_P' Y₂ instY).edist y₁ y₂).toENNReal =
        ((@schreierGraph Qbar _ S_Qbar Y₂ instY₂).edist y₁ y₂).toENNReal
      rw [hgraph]
    rw [← hmet_eq]
    exact @id_isEMetricQuasiIsometric_schreier P Y₂ _ instY S_P' S_P hS_P' hS_P
  exact @IsQuasiIsometric.trans X Y₂ Y₂
    (schreierEMetricSpace S_M X)
    (@schreierEMetricSpace Qbar _ S_Qbar Y₂ instY₂)
    (@schreierEMetricSpace P _ S_P Y₂ instY)
    hqi_12 hqi_23

end LatticeReduction

end Papers.arxiv_2609_17177
