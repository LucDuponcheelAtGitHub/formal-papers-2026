module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Hanfeng Li, Ruiwen Li, "On the
   denseness of distal points", arXiv:2607.26446v1, https://arxiv.org/abs/2607.26446v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.GroupAction.FinitarySign
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Papers.arxiv_2607_26446.AlmostAutomorphic

import PaperLib.Dynamics.Minimal.Equicontinuous.Coalescence
import PaperLib.Dynamics.Topological.Minimal.VeechStructure
import PaperLib.GroupTheory.FreeGroup.HallSeparability
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RepresentationTheory.Compact.RepresentativeDensity

/-!
# Section 6: Finite-Index Extensions, Minimally Almost Periodic Groups, and Related Results

This module formalizes Section 6 and Theorem 1.7 of Su Gao, Hanfeng Li, and Ruiwen Li, *On the
denseness of distal points* (`arXiv:2607.26446v1`):

- **Subgroup and quotient properties**: restriction of TIP*-sets to subgroups
  (`IsTIPStarSet.preimage_subgroup`), closure of dense distal points in $(2^G, G)$ under subgroups
  (`dense_isDistalPoint_bernoulliShift_subgroup`), denseness of distal points for the countable
  free group $\mathbb{F}_\omega = \mathrm{FreeGroup}\,\mathbb{N}$
  (`dense_isDistalPoint_bernoulliShift_freeGroup`), and failure of quotient closure
  (`exists_quotient_not_dense_isDistalPoint`).
- **Finite-index extensions**: absence of IP-sets in non-identity left cosets
  (`not_isIPSet_subset_leftCoset_of_notMem`), pushforward of IP*-sets from finite-index subgroups
  (`IsIPStarSet.image_subgroup_val_of_finiteIndex`), and closure of dense distal points in
  $(2^G, G)$ under finite-index group extensions
  (`dense_isDistalPoint_bernoulliShift_of_finiteIndex`,
  `dense_isDistalPoint_bernoulliShift_iff_of_finiteIndex`).
- **Minimally almost periodic (MinAP) groups**: equivalence for any countable discrete group $G$
  between `IsMinAP G`, having only $\{\overline{0}, \overline{1}\}$ as distal points in $(2^G, G)$,
  and having only $\{\overline{0}, \overline{1}\}$ as almost automorphic points in $(2^G, G)$
  (`thm_sec6_minAP_tfae`, `thm_main4`), instantiated on finitary alternating groups
  (`isMinAP_finitaryAlternating`, `isDistalPoint_bernoulliShift_finitaryAlternating_nat`).
-/

public section

open Filter Function Topology
open scoped Pointwise Uniformity

namespace Papers.arxiv_2607_26446

universe u

/-! ### Section 6.1: Subgroups, Free-Group Quotients, and Finite-Index Extensions -/

/-- If $A \subseteq G$ is a TIP*-set of a group $G$ and $H \le G$ is a subgroup, then
$A \cap H = \{h \in H : (h : G) \in A\}$ is a TIP*-set of $H$. -/
theorem IsTIPStarSet.preimage_subgroup {G : Type u} [Group G] (H : Subgroup G) {A : Set G}
    (hA : IsTIPStarSet A) : IsTIPStarSet {h : H | (h : G) ∈ A} :=
  hA.preimage_monoidHom H.subtype

/-- **Subgroup closure**: if the set of distal points is dense in $(2^G, G)$, then for every
subgroup $H \le G$, the set of distal points is dense in $(2^H, H)$. -/
theorem dense_isDistalPoint_bernoulliShift_subgroup {G : Type u} [Group G] (H : Subgroup G)
    (hdense : Dense {x : BernoulliShift G | IsDistalPoint G x}) :
    Dense {y : BernoulliShift H | IsDistalPoint H y} := by
  classical
  rw [ShiftSpace.dense_iff_forall_cylinder_nonempty] at hdense ⊢
  intro F p
  let emb : H ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
  let F' : Finset G := F.map emb
  let p' : F' → Bool := fun g ↦
    if hex : ∃ u : F, (u.1 : G) = g.1 then p hex.choose else false
  obtain ⟨x, hx_dist, hx_cyl⟩ := hdense F' p'
  let y : BernoulliShift H := ⟨fun h ↦ x (h : G)⟩
  have hy_dist : IsDistalPoint H y := by
    rw [Set.mem_ofPred_eq, bernoulliShift_isDistalPoint_iff_isTIPStarSet] at hx_dist
    rw [bernoulliShift_isDistalPoint_iff_isTIPStarSet]
    exact hx_dist.preimage_subgroup H
  refine ⟨y, hy_dist, ?_⟩
  rw [ShiftSpace.mem_cylinder_iff] at hx_cyl ⊢
  rintro ⟨h, hhF⟩
  have hgF' : (h : G) ∈ F' := Finset.mem_map.mpr ⟨h, hhF, rfl⟩
  have hex : ∃ u : F, (u.1 : G) = (h : G) := ⟨⟨h, hhF⟩, rfl⟩
  have hchoose : hex.choose = ⟨h, hhF⟩ := Subtype.ext (Subtype.ext hex.choose_spec)
  have heval := hx_cyl ⟨(h : G), hgF'⟩
  change x (h : G) = p ⟨h, hhF⟩
  rw [heval]
  simp only [p', hex, ↓reduceDIte, hchoose]

/-- In any finite group $G$, the singleton $\{1\}$ is a $\Delta^*$-set. -/
theorem isDeltaStarSet_singleton_one_of_finite {G : Type u} [Group G] [Finite G] :
    IsDeltaStarSet ({1} : Set G) := by
  refine isDeltaStarSet_iff.mpr fun A hA ↦ ?_
  obtain ⟨g, rfl⟩ := isDeltaSet_iff.mp hA
  obtain ⟨i, j, hij_ne, hgij⟩ := Finite.exists_ne_map_eq_of_infinite g
  wlog hij : i < j generalizing i j
  · exact this j i hij_ne.symm hgij.symm (Nat.lt_of_le_of_ne (Nat.not_lt.mp hij) hij_ne.symm)
  exact ⟨1, rfl, i, j, hij, by rw [hgij, inv_mul_cancel]⟩

/-- In any finite group $G$, every subset $A \subseteq G$ is a TIP*-set. -/
theorem isTIPStarSet_of_finite {G : Type u} [Group G] [Finite G] (A : Set G) :
    IsTIPStarSet A := by
  have h1 : IsIPStarSet ({1} : Set G) := isDeltaStarSet_singleton_one_of_finite.isIPStarSet
  rw [isTIPStarSet_iff]
  intro g
  by_cases hmem : (1 : G) ∈ (· * g) '' A
  · exact Or.inl (h1.mono (Set.singleton_subset_iff.mpr hmem))
  · exact Or.inr (h1.mono (Set.singleton_subset_iff.mpr hmem))

/-- For any finite group $G$, every point in $(2^G, G)$ is distal. -/
theorem isDistalPoint_bernoulliShift_of_finite {G : Type u} [Group G] [Finite G]
    (x : BernoulliShift G) : IsDistalPoint G x :=
  bernoulliShift_isDistalPoint_iff_isTIPStarSet.mpr (isTIPStarSet_of_finite _)

/-- If $a \notin H$ for a subgroup $H \le G$, then the left coset
$aH = \{g \in G : a^{-1} g \in H\}$ contains no IP-set on $G$: for any $g_1, g_2 \in aH$, one has
$g_1 g_2 \notin aH$. -/
theorem not_isIPSet_subset_leftCoset_of_notMem {G : Type u} [Group G] {H : Subgroup G} {a : G}
    (ha : a ∉ H) {M : Set G} (hM : IsIPSet M) (hsub : M ⊆ {g : G | a⁻¹ * g ∈ H}) : False := by
  obtain ⟨x, hx, rfl⟩ := isIPSet_iff.mp hM
  rw [isIPSystem_iff] at hx
  let g₁ : G := x (finSingleton 0)
  let g₂ : G := x (finSingleton 1)
  have hg₁ : a⁻¹ * g₁ ∈ H := hsub ⟨finSingleton 0, rfl⟩
  have hg₂ : a⁻¹ * g₂ ∈ H := hsub ⟨finSingleton 1, rfl⟩
  let α₀₁ : FinNonemptyNat := ⟨{0, 1}, by simp⟩
  have hsort : α₀₁.1.sort (· ≤ ·) = [0, 1] := by
    have h0 : (0 : ℕ) ∉ ({1} : Finset ℕ) := by decide
    have hins := Finset.sort_insert (· ≤ ·) (s := ({1} : Finset ℕ)) (a := 0)
      (fun b hb ↦ by simp at hb; omega) h0
    simpa [α₀₁] using hins
  have hx₀₁ : x α₀₁ = g₁ * g₂ := by
    rw [hx α₀₁, finNonemptyProd_eq_of_sort_eq_cons _ hsort]
    simp [g₁, g₂]
  have hg₁₂ : a⁻¹ * (g₁ * g₂) ∈ H := by
    rw [← hx₀₁]
    exact hsub ⟨α₀₁, rfl⟩
  have ha_mem : (a⁻¹ * g₁)⁻¹ * (a⁻¹ * (g₁ * g₂)) * (a⁻¹ * g₂)⁻¹ ∈ H :=
    H.mul_mem (H.mul_mem (H.inv_mem hg₁) hg₁₂) (H.inv_mem hg₂)
  have halg : (a⁻¹ * g₁)⁻¹ * (a⁻¹ * (g₁ * g₂)) * (a⁻¹ * g₂)⁻¹ = a := by
    simp [mul_assoc]
  rw [halg] at ha_mem
  exact ha ha_mem

/-- If $M \subseteq H$ is an IP-set on $G$ contained in a subgroup $H \le G$, then
$\{h \in H : (h : G) \in M\}$ is an IP-set on $H$. -/
theorem IsIPSet.preimage_subgroup_of_subset {G : Type u} [Group G] (H : Subgroup G) {M : Set G}
    (hM : IsIPSet M) (hsub : M ⊆ (H : Set G)) : IsIPSet {h : H | (h : G) ∈ M} := by
  obtain ⟨x, hx, rfl⟩ := isIPSet_iff.mp hM
  rw [isIPSystem_iff] at hx
  let fH : ℕ → H := fun n ↦ ⟨x (finSingleton n), hsub ⟨finSingleton n, rfl⟩⟩
  refine isIPSet_iff.mpr ⟨finNonemptyProd fH, isIPSystem_finNonemptyProd fH, ?_⟩
  ext h
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨α, hα⟩
    refine ⟨α, Subtype.ext ?_⟩
    have hmap := map_finNonemptyProd H.subtype.toMulHom fH α
    exact hmap.trans ((hx α).symm.trans hα)
  · rintro ⟨α, rfl⟩
    refine ⟨α, ?_⟩
    have hmap := map_finNonemptyProd H.subtype.toMulHom fH α
    exact (hx α).trans hmap.symm

/-- If $H \le G$ is a finite-index subgroup and $S \subseteq H$ is an IP*-set on $H$, then its
image `Subtype.val '' S` is an IP*-set on $G$. -/
theorem IsIPStarSet.image_subgroup_val_of_finiteIndex {G : Type u} [Group G] (H : Subgroup G)
    [H.FiniteIndex] {S : Set H} (hS : IsIPStarSet S) :
    IsIPStarSet ((Subtype.val : H → G) '' S) := by
  have _ : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  refine isIPStarSet_iff.mpr fun N hN ↦ ?_
  let 𝒞 : Set (Set G) := Set.range (fun q : G ⧸ H ↦ {g : G | q = (g : G ⧸ H)})
  have h𝒞fin : 𝒞.Finite := Set.finite_range _
  have hcov : N ⊆ ⋃₀ 𝒞 := fun g _ ↦ Set.mem_sUnion.mpr ⟨_, ⟨(g : G ⧸ H), rfl⟩, rfl⟩
  obtain ⟨C, ⟨q, rfl⟩, M, hM_ip, hM_sub⟩ := hN.exists_subset_of_finite_cover h𝒞fin hcov
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  have hcoset : {g : G | (a : G ⧸ H) = (g : G ⧸ H)} = {g : G | a⁻¹ * g ∈ H} := by
    ext g
    exact QuotientGroup.eq
  have haH : a ∈ H := by
    by_contra ha_not
    have hsub_coset : M ⊆ {g : G | a⁻¹ * g ∈ H} :=
      hM_sub.trans (Set.inter_subset_right.trans hcoset.subset)
    exact not_isIPSet_subset_leftCoset_of_notMem ha_not hM_ip hsub_coset
  have hM_H : M ⊆ (H : Set G) := by
    intro g hgM
    have hmem : a⁻¹ * g ∈ H := hcoset.subset (hM_sub hgM).2
    simpa using H.mul_mem haH hmem
  have hMH_ip : IsIPSet {h : H | (h : G) ∈ M} := hM_ip.preimage_subgroup_of_subset H hM_H
  obtain ⟨h, hhS, hhM⟩ := isIPStarSet_iff.mp hS _ hMH_ip
  exact ⟨(h : G), ⟨h, hhS, rfl⟩, (hM_sub hhM).1⟩

/-- **Finite-index extension closure**: if $H \le G$ is a finite-index subgroup of a group $G$ and
the set of distal points is dense in $(2^H, H)$, then the set of distal points is dense in
$(2^G, G)$. -/
theorem dense_isDistalPoint_bernoulliShift_of_finiteIndex {G : Type u} [Group G] (H : Subgroup G)
    [H.FiniteIndex] (hdense : Dense {y : BernoulliShift H | IsDistalPoint H y}) :
    Dense {x : BernoulliShift G | IsDistalPoint G x} := by
  classical
  by_cases hGfin : Finite G
  · refine dense_iff_inter_open.mpr fun U _ ⟨x, hxU⟩ ↦
      ⟨x, hxU, isDistalPoint_bernoulliShift_of_finite x⟩
  have _ : Infinite G := not_finite_iff_infinite.mp hGfin
  have _ : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  have _ : Infinite H := by
    rw [← not_finite_iff_infinite]
    intro hHfin
    let sec : G ⧸ H → G := fun q ↦ Classical.choose (QuotientGroup.mk_surjective q)
    have hsec (q : G ⧸ H) : (sec q : G ⧸ H) = q :=
      Classical.choose_spec (QuotientGroup.mk_surjective q)
    let toProd : G → (G ⧸ H) × H := fun g ↦
      ((g : G ⧸ H), ⟨(sec (g : G ⧸ H))⁻¹ * g, QuotientGroup.eq.mp (hsec _)⟩)
    have hinj : Function.Injective toProd := by
      intro g₁ g₂ heq
      have hq : (g₁ : G ⧸ H) = (g₂ : G ⧸ H) := congrArg Prod.fst heq
      have hh : (sec (g₁ : G ⧸ H))⁻¹ * g₁ = (sec (g₂ : G ⧸ H))⁻¹ * g₂ :=
        congrArg (fun p : (G ⧸ H) × H ↦ p.2.1) heq
      rw [hq] at hh
      exact mul_left_cancel hh
    exact hGfin (Finite.of_injective toProd hinj)
  rw [ShiftSpace.dense_iff_forall_cylinder_nonempty] at hdense ⊢
  intro F p
  let q₁ : G ⧸ H := ((1 : G) : G ⧸ H)
  have hex_rep (q : G ⧸ H) (hq : q ≠ q₁) : ∃ a : G, (a : G ⧸ H) = q ∧ a ∉ F := by
    obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
    let embH : H ↪ G := ⟨fun h ↦ g₀ * (h : G), fun _ _ heq ↦ Subtype.ext (mul_left_cancel heq)⟩
    let bad : Finset H := F.preimage embH (fun _ _ _ _ h ↦ embH.injective h)
    obtain ⟨h₀, hh₀⟩ := Infinite.exists_notMem_finset bad
    refine ⟨g₀ * (h₀ : G), ?_, fun hmem ↦ hh₀ (Finset.mem_preimage.mpr hmem)⟩
    exact QuotientGroup.eq.mpr (by simp [h₀.2])
  let rep : G ⧸ H → G := fun q ↦
    if hq : q = q₁ then 1 else Classical.choose (hex_rep q hq)
  have hrep_one : rep q₁ = 1 := by simp [rep]
  have hrep_mk (q : G ⧸ H) : (rep q : G ⧸ H) = q := by
    by_cases hq : q = q₁
    · subst hq; simp [rep, q₁]
    · simp only [rep, hq, ↓reduceDIte]
      exact (Classical.choose_spec (hex_rep q hq)).1
  have hrep_notMem {q : G ⧸ H} (hq : q ≠ q₁) : rep q ∉ F := by
    simp only [rep, hq, ↓reduceDIte]
    exact (Classical.choose_spec (hex_rep q hq)).2
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let b₀ : Bool := if h1 : (1 : G) ∈ F then p ⟨1, h1⟩ else false
  let F_ext : Finset G := insert 1 F ∪ Finset.univ.image rep
  let p_ext : G → Bool := fun g ↦ if hg : g ∈ F then p ⟨g, hg⟩ else b₀
  have hp_ext_one : p_ext 1 = b₀ := by dsimp [p_ext, b₀]; split_ifs <;> rfl
  have hp_ext_rep (q : G ⧸ H) : p_ext (rep q) = b₀ := by
    by_cases hq : q = q₁
    · rw [hq, hrep_one, hp_ext_one]
    · simp [p_ext, hrep_notMem hq]
  let embCoset (q : G ⧸ H) : H ↪ G :=
    ⟨fun h ↦ rep q * (h : G), fun _ _ heq ↦ Subtype.ext (mul_left_cancel heq)⟩
  let F_q (q : G ⧸ H) : Finset H :=
    F_ext.preimage (embCoset q) (embCoset q).injective.injOn
  have hone_Fq (q : G ⧸ H) : (1 : H) ∈ F_q q := by
    refine Finset.mem_preimage.mpr ?_
    change rep q * ((1 : H) : G) ∈ F_ext
    rw [Subgroup.coe_one, mul_one]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem rep (Finset.mem_univ q))
  let p_q (q : G ⧸ H) : F_q q → Bool := fun h ↦ p_ext (rep q * (h.1 : G))
  let x_q : G ⧸ H → BernoulliShift H := fun q ↦ Classical.choose (hdense (F_q q) (p_q q))
  have hx_q_spec (q : G ⧸ H) := Classical.choose_spec (hdense (F_q q) (p_q q))
  have hx_q_one (q : G ⧸ H) : x_q q 1 = b₀ := by
    have hcyl := (ShiftSpace.mem_cylinder_iff.mp (hx_q_spec q).2) ⟨1, hone_Fq q⟩
    dsimp only [x_q]
    simpa [p_q, hp_ext_rep q] using hcyl
  let x : BernoulliShift G :=
    ⟨fun g ↦ x_q (g : G ⧸ H) ⟨(rep (g : G ⧸ H))⁻¹ * g, QuotientGroup.eq.mp (hrep_mk _)⟩⟩
  have hx_mul (q : G ⧸ H) (h : H) : x (rep q * (h : G)) = x_q q h := by
    have hmk : ((rep q * (h : G) : G) : G ⧸ H) = q := by
      have heq_rep : (rep q : G ⧸ H) = ((rep q * (h : G) : G) : G ⧸ H) :=
        QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact h.2)
      exact heq_rep.symm.trans (hrep_mk q)
    change x_q ((rep q * (h : G) : G) : G ⧸ H) ⟨_, _⟩ = x_q q h
    generalize_proofs hm
    revert hm
    rw [hmk]
    intro hm
    congr 1
    exact Subtype.ext (inv_mul_cancel_left (rep q) (h : G))
  have hx1 : x 1 = b₀ := by
    have h := hx_mul q₁ 1
    rw [hrep_one, Subgroup.coe_one, mul_one, hx_q_one q₁] at h
    exact h
  have hx_dist : IsDistalPoint G x := by
    rw [bernoulliShift_isDistalPoint_iff_isTIPStarSet, isTIPStarSet_iff_leftMul]
    let A : Set G := {g : G | x g = x 1}
    change ∀ γ : G, IsIPStarSet ((γ * ·) '' A) ∨ IsIPStarSet (((γ * ·) '' A)ᶜ)
    intro γ
    let q₀ : G ⧸ H := ((γ⁻¹ : G) : G ⧸ H)
    let η_inv : H := ⟨(rep q₀)⁻¹ * γ⁻¹, QuotientGroup.eq.mp (hrep_mk q₀)⟩
    let η : H := η_inv⁻¹
    have hγ_inv : γ⁻¹ = rep q₀ * ((η⁻¹ : H) : G) := by
      have hη : η⁻¹ = η_inv := inv_inv η_inv
      rw [hη]
      exact (mul_inv_cancel_left (rep q₀) γ⁻¹).symm
    let B : Set H := {h : H | x_q q₀ h = x_q q₀ 1}
    have hB_tip : IsTIPStarSet B :=
      bernoulliShift_isDistalPoint_iff_isTIPStarSet.mp (hx_q_spec q₀).1
    have hB_iff (h : H) : h ∈ B ↔ rep q₀ * (h : G) ∈ A := by
      simp only [B, A, Set.mem_ofPred_eq, hx_q_one q₀, hx1, hx_mul q₀ h]
    rcases isTIPStarSet_iff_leftMul.mp hB_tip η with hB_ip | hBc_ip
    · left
      refine (hB_ip.image_subgroup_val_of_finiteIndex H).mono ?_
      rintro _ ⟨_, ⟨h, hhB, rfl⟩, rfl⟩
      refine ⟨rep q₀ * (h : G), (hB_iff h).mp hhB, ?_⟩
      have hγ_eq : γ = (η : G) * (rep q₀)⁻¹ := by
        apply inv_injective
        rw [hγ_inv, Subgroup.coe_inv, mul_inv_rev, inv_inv]
      change γ * (rep q₀ * (h : G)) = (η : G) * (h : G)
      rw [hγ_eq, mul_assoc, inv_mul_cancel_left]
    · right
      refine (hBc_ip.image_subgroup_val_of_finiteIndex H).mono ?_
      rintro _ ⟨u, hu_not, rfl⟩ ⟨w, hwA, hγw⟩
      apply hu_not
      refine ⟨η⁻¹ * u, ?_, mul_inv_cancel_left η u⟩
      rw [hB_iff]
      change γ * w = (u : G) at hγw
      have hw_eq : rep q₀ * ((η⁻¹ * u : H) : G) = w := by
        rw [Subgroup.coe_mul, ← mul_assoc, ← hγ_inv, ← hγw, inv_mul_cancel_left]
      rwa [hw_eq]
  refine ⟨x, hx_dist, ?_⟩
  rw [ShiftSpace.mem_cylinder_iff]
  rintro ⟨g, hgF⟩
  let q : G ⧸ H := (g : G ⧸ H)
  let h : H := ⟨(rep q)⁻¹ * g, QuotientGroup.eq.mp (hrep_mk q)⟩
  have hgh : rep q * (h : G) = g := mul_inv_cancel_left (rep q) g
  have hhFq : h ∈ F_q q := by
    refine Finset.mem_preimage.mpr ?_
    change rep q * (h : G) ∈ F_ext
    rw [hgh]
    exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hgF)
  have hcyl := (ShiftSpace.mem_cylinder_iff.mp (hx_q_spec q).2) ⟨h, hhFq⟩
  calc x g = x (rep q * (h : G)) := by rw [hgh]
    _ = x_q q h := hx_mul q h
    _ = p_ext (rep q * (h : G)) := hcyl
    _ = p_ext g := by rw [hgh]
    _ = p ⟨g, hgF⟩ := by simp [p_ext, hgF]

/-- **Finite-index subgroup invariance of dense distal points**: for any group $G$ (in particular
any countably infinite discrete group) and any finite-index subgroup $H \le G$, the set of distal
points is dense in $(2^G, G)$ if and only if the set of distal points is dense in $(2^H, H)$. -/
theorem dense_isDistalPoint_bernoulliShift_iff_of_finiteIndex {G : Type u} [Group G]
    (H : Subgroup G) [H.FiniteIndex] :
    Dense {x : BernoulliShift G | IsDistalPoint G x} ↔
      Dense {y : BernoulliShift H | IsDistalPoint H y} :=
  ⟨dense_isDistalPoint_bernoulliShift_subgroup H,
   dense_isDistalPoint_bernoulliShift_of_finiteIndex H⟩

/-! ### Section 6.2: Minimally Almost Periodic Groups and Theorem 1.7 / Theorem 6.3 -/

private structure DiscreteRange {G Γ : Type u} [Group G] [Group Γ] (π : G →* Γ) : Type u where
  val : π.range

/-- **Equivalence for Minimally Almost Periodic Groups**: for a countable discrete group $G$, the
following are equivalent:
1. $G$ is minimally almost periodic (`IsMinAP G`);
2. $\{x \in 2^G : x \text{ is distal}\} = \{\overline{0}, \overline{1}\}$;
3. $\{x \in 2^G : x \text{ is almost automorphic}\} = \{\overline{0}, \overline{1}\}$. -/
theorem thm_sec6_minAP_tfae (G : Type u) [Group G] [Countable G] [TopologicalSpace G]
    [DiscreteTopology G] :
    List.TFAE
      [IsMinAP G,
       {x : BernoulliShift G | IsDistalPoint G x} = {constZero G, constOne G},
       {x : BernoulliShift G | IsAlmostAutomorphicPt G x} = {constZero G, constOne G}] := by
  tfae_have 1 → 2 := by
    intro hMinAP
    refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
    · intro x hx
      by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      have hex_ne : ∃ g₀ : G, x g₀ ≠ x 1 := by
        by_contra hall
        push Not at hall
        cases hb : x 1
        · exact hnot.1 (ShiftSpace.ext fun g ↦ by rw [hall g, hb, constZero_apply])
        · exact hnot.2 (ShiftSpace.ext fun g ↦ by rw [hall g, hb, constOne_apply])
      obtain ⟨g₀, hg₀⟩ := hex_ne
      have hg₀_ne : g₀ • x ≠ x := by
        intro heq
        have h1 := congrArg (fun z : BernoulliShift G ↦ z 1) heq
        rw [ShiftSpace.smul_apply, one_mul] at h1
        exact hg₀ h1
      let K_set : Set (BernoulliShift G) := closure (MulAction.orbit G x)
      have hK_min : MulAction.IsMinimalSet G K_set :=
        IsDistalPoint.isMinimalSet_closure_orbit hx
      obtain ⟨-, hK_cl, hK_inv, hK_minimal⟩ := MulAction.isMinimalSet_iff.mp hK_min
      let K : Type u := {z : BernoulliShift G // z ∈ K_set}
      have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_cl.isCompact
      have _ : TopologicalSpace.MetrizableSpace K :=
        TopologicalSpace.MetrizableSpace.subtype K_set
      let xK : K := ⟨x, subset_closure (MulAction.mem_orbit_self x)⟩
      let gxK : K := ⟨g₀ • x, subset_closure ⟨g₀, rfl⟩⟩
      have _ : Nontrivial K := ⟨xK, gxK, fun h ↦ hg₀_ne (congrArg Subtype.val h).symm⟩
      let actK : MulAction G K :=
        { smul g z := ⟨g • z.1, hK_inv g ⟨z.1, z.2, rfl⟩⟩
          one_smul z := Subtype.ext (one_smul G z.1)
          mul_smul g₁ g₂ z := Subtype.ext (mul_smul g₁ g₂ z.1) }
      let _ : MulAction G K := actK
      have _ : ContinuousConstSMul G K :=
        ⟨fun g ↦ Continuous.subtype_mk ((continuous_const_smul g).comp continuous_subtype_val) _⟩
      have _ : MulAction.IsMinimal G K := by
        refine ⟨fun z ↦ dense_iff_closure_eq.mpr ?_⟩
        let L : Set (BernoulliShift G) := Subtype.val '' closure (MulAction.orbit G z)
        have hL_sub : L ⊆ K_set := by rintro _ ⟨w, -, rfl⟩; exact w.2
        have hL_ne : L.Nonempty := ⟨z.1, z, subset_closure (MulAction.mem_orbit_self z), rfl⟩
        have hL_cl : IsClosed L :=
          (isClosed_closure.isCompact.image continuous_subtype_val).isClosed
        have hL_inv : ∀ g : G, g • L ⊆ L := by
          rintro g _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          refine ⟨g • w, ?_, rfl⟩
          have himg : g • w ∈ (g • ·) '' closure (MulAction.orbit G z) := ⟨w, hw, rfl⟩
          refine closure_mono ?_
            (image_closure_subset_closure_image (continuous_const_smul g) himg)
          rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
          exact ⟨g * m, mul_smul g m z⟩
        have hLK : L = K_set := hK_minimal hL_sub hL_ne hL_cl hL_inv
        refine Set.eq_univ_of_forall fun w ↦ ?_
        have hwL : w.1 ∈ L := hLK.symm ▸ w.2
        obtain ⟨w', hw', hval⟩ := hwL
        rwa [Subtype.ext hval.symm]
      have hxK_dist : MulAction.IsDistalPt G xK := by
        refine MulAction.isDistalPt_iff.mpr fun y hprox ↦ ?_
        have hproxX : MulAction.Proximal G x y.1 :=
          hprox.map_of_uniformContinuous uniformContinuous_subtype_val fun _ _ ↦ rfl
        exact Subtype.ext (isDistalPoint_iff.mp hx y.1 y.2 hproxX).symm
      obtain ⟨Z, uZ, cptZ, metZ, ntZ, actZ, contZ, minZ, equicZ, -⟩ :=
        PaperLib.MulAction.exists_nontrivial_equicontinuous_factor_of_isPointDistal
          (G := G) (X := K) ⟨xK, hxK_dist⟩
      let _ := uZ; let _ := cptZ; let _ := metZ; let _ := ntZ
      let _ := actZ; let _ := contZ; let _ := minZ; let _ := equicZ
      obtain ⟨z₁, z₂, hz_ne⟩ := exists_pair_ne Z
      have hex_move : ∃ g₁ : G, g₁ • z₁ ≠ z₁ := by
        by_contra hfix
        push Not at hfix
        have horb : MulAction.orbit G z₁ = {z₁} := by
          ext w
          simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
          exact ⟨by rintro ⟨g, rfl⟩; exact hfix g, fun hw ↦ ⟨1, by simp [hw]⟩⟩
        have hcl := (MulAction.dense_orbit G z₁).closure_eq
        rw [horb, closure_singleton] at hcl
        have hz₂_mem : z₂ ∈ ({z₁} : Set Z) := hcl ▸ Set.mem_univ z₂
        exact hz_ne (Set.mem_singleton_iff.mp hz₂_mem).symm
      obtain ⟨g₁, hg₁⟩ := hex_move
      let E : Type u := MulAction.EllisSemigroup G Z
      let φ : G →* E := MulAction.EllisSemigroup.toEllisSemigroupMonoidHom
      have hφ1 : φ g₁ = 1 := isMinAP_iff.mp hMinAP E φ continuous_of_discreteTopology g₁
      exact hg₁ (congrArg (fun p : E ↦ p z₁) hφ1)
    · rcases hx with rfl | rfl
      · exact isDistalPoint_constZero
      · exact isDistalPoint_constOne
  tfae_have 2 → 3 := by
    intro hdist
    refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
    · intro x hx
      rw [← hdist]
      exact IsAlmostAutomorphicPt.isDistalPoint hx
    · rcases hx with rfl | rfl
      · exact isAlmostAutomorphicPt_constZero
      · exact isAlmostAutomorphicPt_constOne
  tfae_have 3 → 1 := by
    classical
    intro hAA
    rw [isMinAP_iff]
    intro Γ _ _ _ _ _ π _ g₀
    by_contra hne
    let H : Type u := DiscreteRange π
    let grpH : Group H :=
      { mul a b := ⟨a.val * b.val⟩
        one := ⟨1⟩
        inv a := ⟨a.val⁻¹⟩
        mul_assoc a b c := congrArg DiscreteRange.mk (mul_assoc a.val b.val c.val)
        one_mul a := congrArg DiscreteRange.mk (one_mul a.val)
        mul_one a := congrArg DiscreteRange.mk (mul_one a.val)
        inv_mul_cancel a := congrArg DiscreteRange.mk (inv_mul_cancel a.val) }
    let topH : TopologicalSpace H := ⊥
    let _ := grpH; let _ := topH
    have _ : DiscreteTopology H := ⟨rfl⟩
    let q : G →* H :=
      { toFun g := ⟨π.rangeRestrict g⟩
        map_one' := congrArg DiscreteRange.mk (map_one π.rangeRestrict)
        map_mul' a b := congrArg DiscreteRange.mk (map_mul π.rangeRestrict a b) }
    have hq_surj : Surjective q := by
      rintro ⟨⟨_, g, rfl⟩⟩
      exact ⟨g, rfl⟩
    have _ : Countable H := hq_surj.countable
    have hMAP_H : IsMAP H := by
      rw [isMAP_iff_forall_ne_one]
      intro h hh
      let ι : H →* Γ :=
        { toFun a := a.val.1
          map_one' := rfl
          map_mul' _ _ := rfl }
      refine ⟨Γ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι,
        continuous_of_discreteTopology, ?_⟩
      intro hι1
      exact hh (congrArg DiscreteRange.mk (Subtype.ext hι1))
    have hdense_H : Dense {y : BernoulliShift H | IsAlmostAutomorphicPt H y} :=
      (dense_isAlmostAutomorphicPt_iff_isMAP H).mpr hMAP_H
    let h₀ : H := q g₀
    have hh₀_ne : h₀ ≠ 1 := fun heq ↦
      hne (congrArg (fun a : H ↦ a.val.1) heq)
    let FH : Finset H := {1, h₀}
    let pH : FH → Bool := fun h ↦ decide (h.1 = 1)
    obtain ⟨y, hyAA, hy_cyl⟩ :=
      (ShiftSpace.dense_iff_forall_cylinder_nonempty.mp hdense_H) FH pH
    rw [ShiftSpace.mem_cylinder_iff] at hy_cyl
    have hy1 : y 1 = true := by simpa [pH] using hy_cyl ⟨1, by simp [FH]⟩
    have hyh₀ : y h₀ = false := by simpa [pH, hh₀_ne] using hy_cyl ⟨h₀, by simp [FH]⟩
    let A : Set H := {h : H | y h = y 1}
    have hA_td : IsTDeltaStarSet A :=
      bernoulliShift_isAlmostAutomorphicPt_iff_isTDeltaStarSet.mp hyAA
    let B : Set G := q ⁻¹' A
    have hB_td : IsTDeltaStarSet B := hA_td.preimage_monoidHom q
    have h1B : (1 : G) ∈ B := by simp [B, A]
    have hg₀_not_B : g₀ ∉ B := by
      change y h₀ ≠ y 1
      rw [hyh₀, hy1]
      decide
    let x : BernoulliShift G := ⟨fun g ↦ decide (g ∈ B)⟩
    have hx1 : x 1 = true := decide_eq_true h1B
    have hxg₀ : x g₀ = false := decide_eq_false hg₀_not_B
    have hset_x : {g : G | x g = x 1} = B := by
      ext g
      simp [x, hx1]
    have hxAA : x ∈ {z : BernoulliShift G | IsAlmostAutomorphicPt G z} :=
      bernoulliShift_isAlmostAutomorphicPt_iff_isTDeltaStarSet.mpr (hset_x ▸ hB_td)
    rw [hAA] at hxAA
    rcases hxAA with hzero | hone
    · have h1 := congrArg (fun z : BernoulliShift G ↦ z 1) hzero
      rw [hx1, constZero_apply] at h1
      exact Bool.noConfusion h1
    · have hg := congrArg (fun z : BernoulliShift G ↦ z g₀) hone
      rw [hxg₀, constOne_apply] at hg
      exact Bool.noConfusion hg
  tfae_finish

/-- **Characterization of minimally almost periodic groups via Bernoulli shifts**: for a countable
discrete group $G$, the following are equivalent:
1. $\overline{0}$ and $\overline{1}$ are the only distal points in $(2^G, G)$;
2. $\overline{0}$ and $\overline{1}$ are the only almost automorphic points in $(2^G, G)$;
3. $G$ is minimally almost periodic (`IsMinAP G`). -/
theorem thm_main4 (G : Type u) [Group G] [Countable G] [TopologicalSpace G]
    [DiscreteTopology G] :
    List.TFAE
      [{x : BernoulliShift G | IsDistalPoint G x} = {constZero G, constOne G},
       {x : BernoulliShift G | IsAlmostAutomorphicPt G x} = {constZero G, constOne G},
       IsMinAP G] := by
  have h := thm_sec6_minAP_tfae G
  tfae_have 1 ↔ 3 := h.out 2 1
  tfae_have 2 ↔ 3 := h.out 3 1
  tfae_finish

/-! ### Explicit Instantiations: $\mathrm{Alt}(\mathbb{N})$ is MinAP & Quotient Counterexample -/

private theorem card_le_two_pow_finrank_of_commuting_involutions :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = n →
      ∀ (A : Finset (V →ₗ[ℂ] V)),
        (∀ a ∈ A, a * a = 1) →
        (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
        A.card ≤ 2 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hdim A hinv hcomm
    classical
    by_cases hscalar : ∀ a ∈ A, a = 1 ∨ a = -1
    · cases n with
      | zero =>
        have _ : Subsingleton V := Module.finrank_zero_iff.mp hdim
        have hsub : A ⊆ {1} := fun a _ ↦
          Finset.mem_singleton.mpr (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
        exact (Finset.card_le_card hsub).trans (by simp)
      | succ k =>
        have hsub : A ⊆ {1, -1} := fun a ha ↦ by
          rcases hscalar a ha with rfl | rfl <;> simp
        have hle2 : A.card ≤ 2 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have h2pow : 2 ≤ 2 ^ (k + 1) := by
          rw [pow_succ']
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
          omega
        exact hle2.trans h2pow
    · push Not at hscalar
      obtain ⟨a₀, ha₀A, ha₀_ne1, ha₀_nem1⟩ := hscalar
      let Wp : Submodule ℂ V := LinearMap.ker (a₀ - 1)
      let Wm : Submodule ℂ V := LinearMap.ker (a₀ + 1)
      have ha₀_sq (v : V) : a₀ (a₀ v) = v := by
        have := LinearMap.congr_fun (hinv a₀ ha₀A) v
        simpa using this
      have hsup : Wp ⊔ Wm = ⊤ := by
        rw [eq_top_iff]
        intro v _
        let vp : V := (2⁻¹ : ℂ) • (v + a₀ v)
        let vm : V := (2⁻¹ : ℂ) • (v - a₀ v)
        have hvp : vp ∈ Wp := by
          dsimp only [Wp]
          rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self]
          simp [vp, map_smul, map_add, ha₀_sq, add_comm]
        have hvm : vm ∈ Wm := by
          dsimp only [Wm]
          rw [LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self]
          dsimp only [vm]
          rw [map_smul, map_sub, ha₀_sq, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero]
        have hsum : vp + vm = v := by
          dsimp [vp, vm]
          rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ v, smul_smul]
          norm_num
        rw [← hsum]
        exact Submodule.add_mem_sup hvp hvm
      have hinf : Wp ⊓ Wm = ⊥ := by
        rw [eq_bot_iff]
        intro v ⟨hvp, hvm⟩
        change v ∈ LinearMap.ker (a₀ - 1) at hvp
        change v ∈ LinearMap.ker (a₀ + 1) at hvm
        rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hvp
        rw [LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self] at hvm
        rw [hvp, ← two_smul ℂ v] at hvm
        exact (smul_eq_zero.mp hvm).resolve_left two_ne_zero
      have hdim_sum : Module.finrank ℂ Wp + Module.finrank ℂ Wm = n := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq Wp Wm
        rw [hsup, hinf, finrank_top, finrank_bot, add_zero, hdim] at h
        exact h.symm
      have hWp_ne : Wp ≠ ⊤ := by
        intro htop
        apply ha₀_ne1
        ext v
        have hv : v ∈ Wp := htop ▸ Submodule.mem_top
        change v ∈ LinearMap.ker (a₀ - 1) at hv
        rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self] at hv
        exact sub_eq_zero.mp hv
      have hWm_ne : Wm ≠ ⊤ := by
        intro htop
        apply ha₀_nem1
        ext v
        have hv : v ∈ Wm := htop ▸ Submodule.mem_top
        change v ∈ LinearMap.ker (a₀ + 1) at hv
        rw [LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self] at hv
        exact eq_neg_of_add_eq_zero_left hv
      have hlt_p : Module.finrank ℂ Wp < n := hdim ▸ Submodule.finrank_lt hWp_ne
      have hlt_m : Module.finrank ℂ Wm < n := hdim ▸ Submodule.finrank_lt hWm_ne
      have hpres_p {b : V →ₗ[ℂ] V} (hb : b ∈ A) : ∀ v ∈ Wp, b v ∈ Wp := by
        intro v hv
        change v ∈ LinearMap.ker (a₀ - 1) at hv
        change b v ∈ LinearMap.ker (a₀ - 1)
        rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self] at hv ⊢
        have hc := LinearMap.congr_fun (hcomm a₀ ha₀A b hb) v
        change a₀ (b v) = b (a₀ v) at hc
        rw [hc, sub_eq_zero.mp hv, sub_self]
      have hpres_m {b : V →ₗ[ℂ] V} (hb : b ∈ A) : ∀ v ∈ Wm, b v ∈ Wm := by
        intro v hv
        change v ∈ LinearMap.ker (a₀ + 1) at hv
        change b v ∈ LinearMap.ker (a₀ + 1)
        rw [LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self] at hv ⊢
        have hc := LinearMap.congr_fun (hcomm a₀ ha₀A b hb) v
        change a₀ (b v) = b (a₀ v) at hc
        rw [hc, eq_neg_of_add_eq_zero_left hv, map_neg, neg_add_cancel]
      let resP (b : A) : Wp →ₗ[ℂ] Wp := LinearMap.restrict b.1 (hpres_p b.2)
      let resM (b : A) : Wm →ₗ[ℂ] Wm := LinearMap.restrict b.1 (hpres_m b.2)
      let Ap : Finset (Wp →ₗ[ℂ] Wp) := Finset.univ.image resP
      let Am : Finset (Wm →ₗ[ℂ] Wm) := Finset.univ.image resM
      have hAp_le : Ap.card ≤ 2 ^ Module.finrank ℂ Wp := by
        refine ih _ hlt_p rfl Ap ?_ ?_
        · intro a ha
          obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp ha
          ext ⟨v, _⟩
          exact LinearMap.congr_fun (hinv b.1 b.2) v
        · intro a₁ ha₁ a₂ ha₂
          obtain ⟨b₁, -, rfl⟩ := Finset.mem_image.mp ha₁
          obtain ⟨b₂, -, rfl⟩ := Finset.mem_image.mp ha₂
          ext ⟨v, _⟩
          exact LinearMap.congr_fun (hcomm b₁.1 b₁.2 b₂.1 b₂.2) v
      have hAm_le : Am.card ≤ 2 ^ Module.finrank ℂ Wm := by
        refine ih _ hlt_m rfl Am ?_ ?_
        · intro a ha
          obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp ha
          ext ⟨v, _⟩
          exact LinearMap.congr_fun (hinv b.1 b.2) v
        · intro a₁ ha₁ a₂ ha₂
          obtain ⟨b₁, -, rfl⟩ := Finset.mem_image.mp ha₁
          obtain ⟨b₂, -, rfl⟩ := Finset.mem_image.mp ha₂
          ext ⟨v, _⟩
          exact LinearMap.congr_fun (hcomm b₁.1 b₁.2 b₂.1 b₂.2) v
      let pairMap : A → Ap × Am := fun b ↦
        (⟨resP b, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩,
         ⟨resM b, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩)
      have hpair_inj : Function.Injective pairMap := by
        intro b₁ b₂ heq
        have hp_eq : resP b₁ = resP b₂ := congrArg (fun q ↦ q.1.1) heq
        have hm_eq : resM b₁ = resM b₂ := congrArg (fun q ↦ q.2.1) heq
        ext v
        have hv_top : v ∈ Wp ⊔ Wm := hsup ▸ Submodule.mem_top
        obtain ⟨vp, hvp, vm, hvm, rfl⟩ := Submodule.mem_sup.mp hv_top
        have h1 : b₁.1 vp = b₂.1 vp := congrArg Subtype.val (LinearMap.congr_fun hp_eq ⟨vp, hvp⟩)
        have h2 : b₁.1 vm = b₂.1 vm := congrArg Subtype.val (LinearMap.congr_fun hm_eq ⟨vm, hvm⟩)
        rw [map_add, map_add, h1, h2]
      calc A.card = Fintype.card A := (Fintype.card_coe A).symm
        _ ≤ Fintype.card (Ap × Am) := Fintype.card_le_of_injective pairMap hpair_inj
        _ = Ap.card * Am.card := by rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
        _ ≤ 2 ^ Module.finrank ℂ Wp * 2 ^ Module.finrank ℂ Wm := Nat.mul_le_mul hAp_le hAm_le
        _ = 2 ^ (Module.finrank ℂ Wp + Module.finrank ℂ Wm) := (pow_add 2 _ _).symm
        _ = 2 ^ n := by rw [hdim_sum]

private theorem exists_commuting_involutions_finitaryAlternating {α : Type u} [Infinite α]
    (m : ℕ) :
    ∃ f : Finset (Fin m) → PaperLib.Equiv.Perm.finitaryAlternating α,
      Function.Injective f ∧
      (∀ s, f s * f s = 1) ∧
      (∀ s₁ s₂, f s₁ * f s₂ = f s₂ * f s₁) := by
  classical
  let σ₀ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  have hσ₀_sq : ∀ k : Fin 4, σ₀ (σ₀ k) = k := by decide
  have hσ₀_zero : σ₀ 0 = 1 := by decide
  let τP (s : Finset (Fin m)) : Equiv.Perm (Fin m × Fin 4) :=
    { toFun p := (p.1, if p.1 ∈ s then σ₀ p.2 else p.2)
      invFun p := (p.1, if p.1 ∈ s then σ₀ p.2 else p.2)
      left_inv := fun ⟨i, k⟩ ↦ by dsimp; by_cases hi : i ∈ s <;> simp [hi, hσ₀_sq]
      right_inv := fun ⟨i, k⟩ ↦ by dsimp; by_cases hi : i ∈ s <;> simp [hi, hσ₀_sq] }
  have hτP_sq (s : Finset (Fin m)) : τP s * τP s = 1 := by
    ext ⟨i, k⟩ <;> dsimp [τP]
    by_cases hi : i ∈ s <;> simp [hi, hσ₀_sq]
  have hτP_comm (s₁ s₂ : Finset (Fin m)) : τP s₁ * τP s₂ = τP s₂ * τP s₁ := by
    ext ⟨i, k⟩ <;> dsimp [τP]
    by_cases h₁ : i ∈ s₁ <;> by_cases h₂ : i ∈ s₂ <;> simp [h₁, h₂, hσ₀_sq]
  have hτP_inj : Function.Injective τP := by
    intro s₁ s₂ heq
    ext i
    have hev := congrArg (fun σ : Equiv.Perm (Fin m × Fin 4) ↦ (σ (i, 0)).2) heq
    dsimp [τP] at hev
    rw [hσ₀_zero] at hev
    by_cases h₁ : i ∈ s₁ <;> by_cases h₂ : i ∈ s₂ <;> simp [h₁, h₂] at hev ⊢
  have hτP_single (j : Fin m) :
      τP {j} = Equiv.swap (j, (0 : Fin 4)) (j, 1) * Equiv.swap (j, 2) (j, 3) := by
    apply Equiv.ext
    rintro ⟨i, k⟩
    by_cases hij : i = j
    · subst hij
      dsimp only [τP, Equiv.coe_fn_mk, Equiv.Perm.mul_apply]
      simp only [Finset.mem_singleton, ↓reduceIte]
      match k with
      | ⟨0, _⟩ =>
        change (i, σ₀ 0) = Equiv.swap (i, 0) (i, 1) (Equiv.swap (i, 2) (i, 3) (i, 0))
        have hsw : Equiv.swap (i, (2 : Fin 4)) (i, 3) (i, 0) = (i, 0) :=
          Equiv.swap_apply_of_ne_of_ne
            (ne_of_apply_ne Prod.snd (by decide : (0 : Fin 4) ≠ 2))
            (ne_of_apply_ne Prod.snd (by decide : (0 : Fin 4) ≠ 3))
        rw [hsw, Equiv.swap_apply_left]
        exact congrArg (Prod.mk i) (by decide : σ₀ 0 = 1)
      | ⟨1, _⟩ =>
        change (i, σ₀ 1) = Equiv.swap (i, 0) (i, 1) (Equiv.swap (i, 2) (i, 3) (i, 1))
        have hsw : Equiv.swap (i, (2 : Fin 4)) (i, 3) (i, 1) = (i, 1) :=
          Equiv.swap_apply_of_ne_of_ne
            (ne_of_apply_ne Prod.snd (by decide : (1 : Fin 4) ≠ 2))
            (ne_of_apply_ne Prod.snd (by decide : (1 : Fin 4) ≠ 3))
        rw [hsw, Equiv.swap_apply_right]
        exact congrArg (Prod.mk i) (by decide : σ₀ 1 = 0)
      | ⟨2, _⟩ =>
        change (i, σ₀ 2) = Equiv.swap (i, 0) (i, 1) (Equiv.swap (i, 2) (i, 3) (i, 2))
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne
          (ne_of_apply_ne Prod.snd (by decide : (3 : Fin 4) ≠ 0))
          (ne_of_apply_ne Prod.snd (by decide : (3 : Fin 4) ≠ 1))]
        exact congrArg (Prod.mk i) (by decide : σ₀ 2 = 3)
      | ⟨3, _⟩ =>
        change (i, σ₀ 3) = Equiv.swap (i, 0) (i, 1) (Equiv.swap (i, 2) (i, 3) (i, 3))
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
          (ne_of_apply_ne Prod.snd (by decide : (2 : Fin 4) ≠ 0))
          (ne_of_apply_ne Prod.snd (by decide : (2 : Fin 4) ≠ 1))]
        exact congrArg (Prod.mk i) (by decide : σ₀ 3 = 2)
      | ⟨n + 4, hk⟩ => omega
    · have hne (c : Fin 4) : (i, k) ≠ (j, c) := fun h ↦ hij (congrArg Prod.fst h)
      dsimp only [τP, Equiv.coe_fn_mk, Equiv.Perm.mul_apply]
      simp only [Finset.mem_singleton, hij, ↓reduceIte]
      rw [Equiv.swap_apply_of_ne_of_ne (hne 2) (hne 3),
        Equiv.swap_apply_of_ne_of_ne (hne 0) (hne 1)]
  have hτP_sign (s : Finset (Fin m)) : Equiv.Perm.sign (τP s) = 1 := by
    induction s using Finset.induction_on with
    | empty =>
      have h1 : τP ∅ = 1 := by ext ⟨i, k⟩ <;> simp [τP]
      rw [h1, map_one]
    | @insert j s hj ih =>
      have hins : τP (insert j s) = τP {j} * τP s := by
        ext ⟨i, k⟩ <;> dsimp [τP]
        by_cases hij : i = j
        · subst hij; simp [hj]
        · simp [hij]
      rw [hins, map_mul, ih, mul_one, hτP_single j, map_mul,
        Equiv.Perm.sign_swap (ne_of_apply_ne Prod.snd (by decide : (0 : Fin 4) ≠ 1)),
        Equiv.Perm.sign_swap (ne_of_apply_ne Prod.snd (by decide : (2 : Fin 4) ≠ 3))]
      decide
  let embNat : Fin m × Fin 4 ↪ ℕ :=
    (Fintype.equivFin (Fin m × Fin 4)).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
  let emb : Fin m × Fin 4 ↪ α := embNat.trans (Infinite.natEmbedding α)
  let F : Finset α := Finset.univ.map emb
  let eF : Fin m × Fin 4 ≃ ↥F :=
    { toFun p := ⟨emb p, Finset.mem_map.mpr ⟨p, Finset.mem_univ p, rfl⟩⟩
      invFun x := (Finset.mem_map.mp x.2).choose
      left_inv p := emb.injective
        (Finset.mem_map.mp (Finset.mem_map.mpr ⟨p, Finset.mem_univ p, rfl⟩)).choose_spec.2
      right_inv x := Subtype.ext (Finset.mem_map.mp x.2).choose_spec.2 }
  let prodSet (s : Finset (Fin m)) : PaperLib.Equiv.Perm.finitaryAlternating α :=
    PaperLib.Equiv.Perm.ofFinsetFinitaryAlternating F
      ⟨eF.permCongr (τP s), Equiv.Perm.mem_alternatingGroup.mpr
        (by rw [Equiv.Perm.sign_permCongr, hτP_sign])⟩
  refine ⟨prodSet, ?_, ?_, ?_⟩
  · exact fun s₁ s₂ heq ↦
      hτP_inj (eF.permCongr.injective
        (congrArg Subtype.val (PaperLib.Equiv.Perm.ofFinsetFinitaryAlternating_injective F heq)))
  · intro s
    dsimp [prodSet]
    rw [← map_mul]
    convert map_one (PaperLib.Equiv.Perm.ofFinsetFinitaryAlternating F) using 2
    apply Subtype.ext
    change eF.permCongr (τP s) * eF.permCongr (τP s) = 1
    rw [← Equiv.permCongr_mul, hτP_sq]
    ext x; simp
  · intro s₁ s₂
    dsimp [prodSet]
    rw [← map_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    change eF.permCongr (τP s₁) * eF.permCongr (τP s₂) =
      eF.permCongr (τP s₂) * eF.permCongr (τP s₁)
    rw [← Equiv.permCongr_mul, hτP_comm, Equiv.permCongr_mul]

/-- The finitely-supported alternating group $\mathrm{Alt}(\alpha)$ (`finitaryAlternating α`) on
any infinite type $\alpha$, equipped with any group or topological structure, is minimally almost
periodic (`IsMinAP`). -/
theorem isMinAP_finitaryAlternating (α : Type u) [Infinite α]
    [TopologicalSpace (PaperLib.Equiv.Perm.finitaryAlternating α)] :
    IsMinAP (PaperLib.Equiv.Perm.finitaryAlternating α) := by
  classical
  rw [isMinAP_iff]
  intro K _ _ _ _ _ φ _ g₀
  by_contra hne
  obtain ⟨d, π, _, hπ_ne⟩ := TauCeti.exists_contRepresentation_apply_ne (𝕜 := ℂ) (φ g₀) 1 hne
  rw [map_one] at hπ_ne
  have hex_ψ : ∃ ψ : PaperLib.Equiv.Perm.finitaryAlternating α →*
      (EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d)), Function.Injective ψ := by
    let ψ : PaperLib.Equiv.Perm.finitaryAlternating α →*
        (EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d)) :=
      { toFun g := (π (φ g)).toLinearMap
        map_one' := by ext v; simp
        map_mul' g₁ g₂ := by ext v; simp }
    have hψ_ker_ne_top : (π.toMonoidHom.comp φ).ker ≠ ⊤ := fun htop ↦ by
      have hmem : g₀ ∈ (π.toMonoidHom.comp φ).ker := htop ▸ Subgroup.mem_top g₀
      exact hπ_ne (MonoidHom.mem_ker.mp hmem)
    have hsimple : IsSimpleGroup (PaperLib.Equiv.Perm.finitaryAlternating α) := inferInstance
    have hker_bot : (π.toMonoidHom.comp φ).ker = ⊥ :=
      (hsimple.eq_bot_or_eq_top_of_normal _).resolve_right hψ_ker_ne_top
    have hπφ_inj : Function.Injective (π.toMonoidHom.comp φ) :=
      (MonoidHom.ker_eq_bot_iff _).mp hker_bot
    exact ⟨ψ, fun _ _ heq ↦ hπφ_inj (ContinuousLinearMap.ext fun v ↦ LinearMap.congr_fun heq v)⟩
  obtain ⟨ψ, hψ_inj⟩ := hex_ψ
  obtain ⟨f, hf_inj, hf_sq, hf_comm⟩ :=
    exists_commuting_involutions_finitaryAlternating (α := α) (d + 1)
  let A := Finset.univ.image (ψ ∘ f)
  have hcard_A : A.card = 2 ^ (d + 1) := by
    dsimp only [A]
    rw [Finset.card_image_of_injective _ (hψ_inj.comp hf_inj), Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin]
  have hdim_V : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) = d := by simp
  have hle_d : A.card ≤ 2 ^ d := by
    refine card_le_two_pow_finrank_of_commuting_involutions d hdim_V A ?_ ?_
    · intro a ha
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp ha
      change ψ (f s) * ψ (f s) = 1
      rw [← map_mul, hf_sq, map_one]
    · intro a₁ ha₁ a₂ ha₂
      obtain ⟨s₁, -, rfl⟩ := Finset.mem_image.mp ha₁
      obtain ⟨s₂, -, rfl⟩ := Finset.mem_image.mp ha₂
      change ψ (f s₁) * ψ (f s₂) = ψ (f s₂) * ψ (f s₁)
      rw [← map_mul, hf_comm, map_mul]
  rw [hcard_A] at hle_d
  have hlt : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self d)
  omega

/-- For the finitary alternating group $\mathrm{Alt}(\mathbb{N})$, $\overline{0}$ and
$\overline{1}$ are the only distal points in $(2^{\mathrm{Alt}(\mathbb{N})},
\mathrm{Alt}(\mathbb{N}))$. -/
theorem isDistalPoint_bernoulliShift_finitaryAlternating_nat :
    {x : BernoulliShift (PaperLib.Equiv.Perm.finitaryAlternating ℕ) |
      IsDistalPoint (PaperLib.Equiv.Perm.finitaryAlternating ℕ) x} =
    {constZero (PaperLib.Equiv.Perm.finitaryAlternating ℕ),
     constOne (PaperLib.Equiv.Perm.finitaryAlternating ℕ)} := by
  let Q := PaperLib.Equiv.Perm.finitaryAlternating ℕ
  have _ : Countable Q := Subtype.countable
  let topQ : TopologicalSpace Q := ⊥
  let _ := topQ
  have _ : DiscreteTopology Q := ⟨rfl⟩
  exact ((thm_sec6_minAP_tfae Q).out 1 2).mp (isMinAP_finitaryAlternating ℕ)

/-- The countable free group $\mathbb{F}_\omega = \mathrm{FreeGroup}\,\mathbb{N}$ has a dense set
of distal points in $(2^{\mathbb{F}_\omega}, \mathbb{F}_\omega)$. -/
theorem dense_isDistalPoint_bernoulliShift_freeGroup :
    Dense {x : BernoulliShift (FreeGroup ℕ) | IsDistalPoint (FreeGroup ℕ) x} := by
  have hsurj : Surjective (FreeGroup.mk (α := ℕ)) := Quot.ind fun L ↦ ⟨L, rfl⟩
  have _ : Countable (FreeGroup ℕ) := hsurj.countable
  let topF : TopologicalSpace (FreeGroup ℕ) := ⊥
  let _ := topF
  have _ : DiscreteTopology (FreeGroup ℕ) := ⟨rfl⟩
  have _ : Group.ResiduallyFinite (FreeGroup ℕ) := IsFreeGroup.residuallyFinite (FreeGroup ℕ)
  exact (isMAP_of_residuallyFinite (FreeGroup ℕ)).dense_isDistalPoint

/-- Every countable group $G$ is a surjective homomorphic image of $\mathrm{FreeGroup}\,\mathbb{N}$.
-/
theorem exists_surjective_monoidHom_freeGroup_nat (G : Type u) [Group G] [Countable G] :
    ∃ φ : FreeGroup ℕ →* G, Surjective φ := by
  obtain ⟨f, hf⟩ := exists_surjective_nat G
  exact ⟨FreeGroup.lift f, FreeGroup.lift_surjective_of_surjective hf⟩

/-- **Failure of quotient closure**: there exist countable groups $F$ and $Q$ and a surjective
group homomorphism $\varphi : F \to^* Q$ such that distal points are dense in $(2^F, F)$ whereas
distal points are *not* dense in $(2^Q, Q)$. -/
theorem exists_quotient_not_dense_isDistalPoint :
    ∃ (F Q : Type) (_ : Group F) (_ : Countable F) (_ : Group Q) (_ : Countable Q)
      (φ : F →* Q),
      Surjective φ ∧
      Dense {x : BernoulliShift F | IsDistalPoint F x} ∧
      ¬ Dense {y : BernoulliShift Q | IsDistalPoint Q y} := by
  have hsurjF : Surjective (FreeGroup.mk (α := ℕ)) := Quot.ind fun L ↦ ⟨L, rfl⟩
  have _ : Countable (FreeGroup ℕ) := hsurjF.countable
  let Q := PaperLib.Equiv.Perm.finitaryAlternating ℕ
  have _ : Countable Q := Subtype.countable
  obtain ⟨φ, hφ⟩ := exists_surjective_monoidHom_freeGroup_nat Q
  refine ⟨FreeGroup ℕ, Q, inferInstance, inferInstance, inferInstance, inferInstance, φ, hφ,
    dense_isDistalPoint_bernoulliShift_freeGroup, ?_⟩
  intro hdenseQ
  rw [isDistalPoint_bernoulliShift_finitaryAlternating_nat] at hdenseQ
  have hcl : closure ({constZero Q, constOne Q} : Set (BernoulliShift Q)) = Set.univ :=
    hdenseQ.closure_eq
  have hcl_fin : closure ({constZero Q, constOne Q} : Set (BernoulliShift Q)) =
      {constZero Q, constOne Q} :=
    ((Set.finite_singleton (constOne Q)).insert (constZero Q)).isClosed.closure_eq
  rw [hcl_fin] at hcl
  obtain ⟨q₁, q₂, hq_ne⟩ := exists_pair_ne Q
  classical
  let z : BernoulliShift Q := ⟨fun q ↦ decide (q = q₁)⟩
  have hz_mem : z ∈ ({constZero Q, constOne Q} : Set (BernoulliShift Q)) :=
    hcl ▸ Set.mem_univ z
  rcases hz_mem with hz0 | hz1
  · have h1 := congrArg (fun w : BernoulliShift Q ↦ w q₁) hz0
    simp [z] at h1
  · have h2 := congrArg (fun w : BernoulliShift Q ↦ w q₂) hz1
    simp [z, hq_ne.symm] at h2

end Papers.arxiv_2607_26446
