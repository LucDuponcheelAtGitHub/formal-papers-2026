module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Damele, "A Schur--Zassenhaus Theorem
   for Finite Skew Braces", arXiv:2606.29295v2, https://arxiv.org/abs/2606.29295. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.GroupTheory.Factorization.Hall
public import PaperLib.GroupTheory.GroupAction.FixedPointClass

import PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder
import TauCeti.GroupTheory.Complement.Local
import TauCeti.GroupTheory.Solvable

/-!
# Group-Theoretic $\pi$-Theory and the $D_\pi$-Property

This module formalizes Section 2 (`main__12_.tex:186-265`) of Marco Damele, *"A Schur--Zassenhaus
Theorem for Finite Skew Braces"* (`arXiv:2606.29295v2`):

1. **$\pi$-subgroups, Hall $\pi$-subgroups, and the $D_\pi$-property**: prime-divisor
   characterizations of `IsPiGroup` and `Subgroup.IsHallPiSubgroup` on finite groups, the literal
   three-part definition `HasDPiProperty π G` (`hasDPiProperty_def`, `hasDPiProperty_iff`), and
   equivalence with `Group.SatisfiesPiSylow π G` (`hasDPiProperty_iff_satisfiesPiSylow`).
2. **Normal Hall $\pi'$-subgroup criterion** (`hasDPiProperty_of_normal_isHallPiSubgroup_compl` and
   `satisfiesPiSylow_of_normal_isHallPiSubgroup_compl`): a finite group `X` with a normal Hall
   $\pi^c$-subgroup `M ◁ X` satisfies `HasDPiProperty π X`, proved faithfully via Feit–Thompson
   odd-order solvability (`Group.isSolvable_of_odd_natCard`), Schur–Zassenhaus complement existence
   (`Subgroup.exists_right_complement'_of_coprime`), and Schur–Zassenhaus complement conjugacy
   (`Subgroup.IsComplement'.exists_conj_eq_of_isSolvable_left` and
   `Subgroup.IsComplement'.exists_conj_eq_of_isSolvable_right`).
3. **Hall subgroups of trifactorized groups** (`exists_hallPiSubgroups_of_isTrifactorization`): if
   a finite group `G = K C = K D = D C` with `K ◁ G` has `G`, `C`, and `D` satisfying
   `HasDPiProperty π`, then there exist Hall $\pi$-subgroups `G_π ≤ G`, `K_π ≤ K`, `C_π ≤ C`,
   `D_π ≤ D` forming a local trifactorization `G_π = K_π C_π = K_π D_π = D_π C_π`.
4. **Domain-authentic non-vacuity witness** (`permFinThree_alternating_hasDPiProperty_witness`):
   `alternatingGroup (Fin 3)` is a nontrivial proper normal Hall $\{2\}^c$-subgroup of the
   non-abelian group `Equiv.Perm (Fin 3)`, yielding `HasDPiProperty {2} (Equiv.Perm (Fin 3))`.

## Axioms

Uses standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) plus the allowlisted
`PaperLib` pillar `Group.isSolvable_of_odd_natCard` (Feit–Thompson odd-order solvability).
-/

public section

namespace Papers.arxiv_2606_29295

open scoped Pointwise IsMulCommutative

/-! ### 1. $\pi$-subgroups, Hall $\pi$-subgroups, and the $D_\pi$-property -/

section DPiDefinition

variable {π : Set ℕ} {G : Type*} [Group G]

/-- In a finite group `G`, a subgroup `H ≤ G` is a $\pi$-subgroup if and only if every prime
divisor of `Nat.card H` belongs to `π`. -/
theorem isPiGroup_subgroup_iff_prime_dvd_card [Finite G] {H : Subgroup G} :
    IsPiGroup π H ↔ ∀ p : ℕ, p.Prime → p ∣ Nat.card H → p ∈ π :=
  isPiGroup_iff_prime_dvd_card

/-- In a finite group `G`, a subgroup `H ≤ G` is a Hall $\pi$-subgroup if and only if every prime
divisor of `Nat.card H` lies in `π` and no prime divisor of `H.index` lies in `π`. -/
theorem isHallPiSubgroup_iff_prime_dvd [Finite G] {H : Subgroup G} :
    H.IsHallPiSubgroup π ↔
      (∀ p : ℕ, p.Prime → p ∣ Nat.card H → p ∈ π) ∧
        (∀ p : ℕ, p.Prime → p ∣ H.index → p ∉ π) := by
  rw [Subgroup.isHallPiSubgroup_iff_of_finite, isPiGroup_iff_prime_dvd_card]
  exact and_congr_right fun _ ↦
    ⟨fun h p hp hdvd hpπ ↦ h p hp hpπ hdvd, fun h p hp hpπ hdvd ↦ h p hp hdvd hpπ⟩

variable (π G) in
/-- A group `G` satisfies the *$D_\pi$-property* (`HasDPiProperty π G`) if:
1. `G` possesses at least one Hall $\pi$-subgroup;
2. every $\pi$-subgroup of `G` is contained in a Hall $\pi$-subgroup of `G`; and
3. any two Hall $\pi$-subgroups of `G` are conjugate in `G`. -/
@[expose]
def HasDPiProperty : Prop :=
  (∃ H : Subgroup G, H.IsHallPiSubgroup π) ∧
    (∀ K : Subgroup G, IsPiGroup π K → ∃ H : Subgroup G, H.IsHallPiSubgroup π ∧ K ≤ H) ∧
    (∀ H₁ H₂ : Subgroup G, H₁.IsHallPiSubgroup π → H₂.IsHallPiSubgroup π →
      ∃ g : G, MulAut.conj g • H₁ = H₂)

variable (π G) in
/-- Definitional equality unfolding `HasDPiProperty`. -/
theorem hasDPiProperty_def :
    HasDPiProperty π G =
      ((∃ H : Subgroup G, H.IsHallPiSubgroup π) ∧
        (∀ K : Subgroup G, IsPiGroup π K → ∃ H : Subgroup G, H.IsHallPiSubgroup π ∧ K ≤ H) ∧
        (∀ H₁ H₂ : Subgroup G, H₁.IsHallPiSubgroup π → H₂.IsHallPiSubgroup π →
          ∃ g : G, MulAut.conj g • H₁ = H₂)) :=
  rfl

/-- Logical characterization of `HasDPiProperty`. -/
@[simp, grind =]
theorem hasDPiProperty_iff :
    HasDPiProperty π G ↔
      (∃ H : Subgroup G, H.IsHallPiSubgroup π) ∧
        (∀ K : Subgroup G, IsPiGroup π K → ∃ H : Subgroup G, H.IsHallPiSubgroup π ∧ K ≤ H) ∧
        (∀ H₁ H₂ : Subgroup G, H₁.IsHallPiSubgroup π → H₂.IsHallPiSubgroup π →
          ∃ g : G, MulAut.conj g • H₁ = H₂) :=
  Iff.rfl

/-- Existence of a Hall $\pi$-subgroup from `HasDPiProperty`. -/
theorem HasDPiProperty.exists_isHallPiSubgroup (hG : HasDPiProperty π G) :
    ∃ H : Subgroup G, H.IsHallPiSubgroup π :=
  hG.1

/-- Domination of $\pi$-subgroups from `HasDPiProperty`. -/
theorem HasDPiProperty.exists_le_isHallPiSubgroup (hG : HasDPiProperty π G)
    {K : Subgroup G} (hK : IsPiGroup π K) :
    ∃ H : Subgroup G, H.IsHallPiSubgroup π ∧ K ≤ H :=
  hG.2.1 K hK

/-- Conjugacy of Hall $\pi$-subgroups from `HasDPiProperty`. -/
theorem HasDPiProperty.exists_conj_eq (hG : HasDPiProperty π G)
    {H₁ H₂ : Subgroup G} (h₁ : H₁.IsHallPiSubgroup π) (h₂ : H₂.IsHallPiSubgroup π) :
    ∃ g : G, MulAut.conj g • H₁ = H₂ :=
  hG.2.2 H₁ H₂ h₁ h₂

/-- Conversion from `HasDPiProperty` to `Group.SatisfiesPiSylow`. -/
theorem HasDPiProperty.satisfiesPiSylow (hG : HasDPiProperty π G) :
    Group.SatisfiesPiSylow π G :=
  hG.2

/-- Conversion from `Group.SatisfiesPiSylow` to `HasDPiProperty` (using `⊥` as a trivial
$\pi$-subgroup to obtain existence of a Hall $\pi$-subgroup). -/
theorem HasDPiProperty.of_satisfiesPiSylow (hG : Group.SatisfiesPiSylow π G) :
    HasDPiProperty π G :=
  ⟨hG.exists_isHallPiSubgroup, hG.1, hG.2⟩

/-- Equivalence between `HasDPiProperty π G` and `Group.SatisfiesPiSylow π G`. -/
theorem hasDPiProperty_iff_satisfiesPiSylow :
    HasDPiProperty π G ↔ Group.SatisfiesPiSylow π G :=
  ⟨HasDPiProperty.satisfiesPiSylow, HasDPiProperty.of_satisfiesPiSylow⟩

end DPiDefinition

/-! ### 2. Normal Hall $\pi'$-subgroup criterion -/

section NormalHallComplementCriterion

private lemma coprime_natCard_index_of_isHallPiSubgroup_compl {X : Type*} [Group X] [Finite X]
    {π : Set ℕ} {M : Subgroup X} (hM : M.IsHallPiSubgroup πᶜ) :
    (Nat.card M).Coprime M.index := by
  by_contra hncop
  obtain ⟨p, hp, hdvd_card, hdvd_idx⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncop
  have hp_compl : p ∈ πᶜ := (isPiGroup_iff_prime_dvd_card.mp hM.isPiGroup) p hp hdvd_card
  exact hM.not_dvd_index hp hp_compl hdvd_idx

private lemma isSolvable_or_isSolvable_quotient_of_coprime {X : Type*} [Group X] [Finite X]
    {M : Subgroup X} [M.Normal] (hcop : (Nat.card M).Coprime M.index) :
    Group.IsSolvable M ∨ Group.IsSolvable (X ⧸ M) := by
  have hodd : Odd (Nat.card M) ∨ Odd (Nat.card (X ⧸ M)) := by
    by_contra! hev
    have h2 : 2 ∣ Nat.gcd (Nat.card M) M.index :=
      Nat.dvd_gcd (even_iff_two_dvd.mp hev.1) (M.index_eq_card ▸ even_iff_two_dvd.mp hev.2)
    rw [hcop.gcd_eq_one] at h2
    omega
  rcases hodd with hM_odd | hQ_odd
  · exact Or.inl (Group.isSolvable_of_odd_natCard hM_odd)
  · exact Or.inr (Group.isSolvable_of_odd_natCard hQ_odd)

private lemma isHallPiSubgroup_of_isComplement'_compl {X : Type*} [Group X] [Finite X]
    {π : Set ℕ} {M L : Subgroup X} (hM : M.IsHallPiSubgroup πᶜ)
    (hML : M.IsComplement' L) : L.IsHallPiSubgroup π := by
  rw [Subgroup.isHallPiSubgroup_iff_of_finite]
  refine ⟨isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦ ?_, fun p hp hpπ hdvd ↦ ?_⟩
  · rw [← hML.symm.index_eq_card] at hdvd
    by_contra hp_not
    exact hM.not_dvd_index hp hp_not hdvd
  · rw [hML.index_eq_card] at hdvd
    exact ((isPiGroup_iff_prime_dvd_card.mp hM.isPiGroup) p hp hdvd) hpπ

private lemma isComplement'_of_isHallPiSubgroup {X : Type*} [Group X] [Finite X]
    {π : Set ℕ} {M L H : Subgroup X} (hM : M.IsHallPiSubgroup πᶜ)
    (hL : L.IsHallPiSubgroup π) (hML : M.IsComplement' L) (hH : H.IsHallPiSubgroup π) :
    M.IsComplement' H := by
  have hdisj : Disjoint M H :=
    IsPiGroup.disjoint_of_disjoint disjoint_compl_left hM.isPiGroup hH.isPiGroup
  have hcard : Nat.card M * Nat.card H = Nat.card X := by
    rw [hH.natCard_eq hL, hML.card_mul_card]
  exact Subgroup.isComplement'_of_card_mul_and_disjoint hcard hdisj

private lemma exists_conj_eq_of_isComplement'_of_isSolvable_or_quotient {X : Type*} [Group X]
    [Finite X] {M L H : Subgroup X} [M.Normal]
    (hsolv : Group.IsSolvable M ∨ Group.IsSolvable (X ⧸ M))
    (hcop : (Nat.card M).Coprime M.index)
    (hML : M.IsComplement' L) (hMH : M.IsComplement' H) :
    ∃ g : X, MulAut.conj g • L = H := by
  have hcop_ML : (Nat.card M).Coprime (Nat.card L) := by
    rwa [← hML.symm.index_eq_card]
  rcases hsolv with hM_solv | hQ_solv
  · exact hML.exists_conj_eq_of_isSolvable_left hMH hcop_ML
  · have : Group.IsSolvable L :=
      (MulEquiv.isSolvable_congr hML.symm.QuotientMulEquiv).mp hQ_solv
    exact hML.exists_conj_eq_of_isSolvable_right hMH hcop_ML

/-- A finite group `X` possessing a normal Hall $\pi'$-subgroup `M ◁ X` satisfies the
$D_\pi$-property (`HasDPiProperty π X`). -/
theorem hasDPiProperty_of_normal_isHallPiSubgroup_compl {X : Type*} [Group X] [Finite X]
    (π : Set ℕ) {M : Subgroup X} [M.Normal] (hM : M.IsHallPiSubgroup πᶜ) :
    HasDPiProperty π X := by
  have hcop : (Nat.card M).Coprime M.index :=
    coprime_natCard_index_of_isHallPiSubgroup_compl hM
  have hsolv : Group.IsSolvable M ∨ Group.IsSolvable (X ⧸ M) :=
    isSolvable_or_isSolvable_quotient_of_coprime hcop
  obtain ⟨L, hML⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hL : L.IsHallPiSubgroup π := isHallPiSubgroup_of_isComplement'_compl hM hML
  have hconj_L : ∀ H : Subgroup X, H.IsHallPiSubgroup π → ∃ g : X, MulAut.conj g • L = H := by
    intro H hH
    exact exists_conj_eq_of_isComplement'_of_isSolvable_or_quotient hsolv hcop hML
      (isComplement'_of_isHallPiSubgroup hM hL hML hH)
  refine ⟨⟨L, hL⟩, fun P hP ↦ ?_, fun H₁ H₂ h₁ h₂ ↦ ?_⟩
  · let Y : Subgroup X := P ⊔ M
    let L₀ : Subgroup X := L ⊓ Y
    have hPY : P ≤ Y := le_sup_left
    have hMY : M ≤ Y := le_sup_right
    have hL₀Y : L₀ ≤ Y := inf_le_right
    have hM_Y_norm : (M.subgroupOf Y).Normal := Subgroup.normal_subgroupOf
    have hMP_disj : Disjoint M P :=
      IsPiGroup.disjoint_of_disjoint disjoint_compl_left hM.isPiGroup hP
    have hMP_loc : M.IsLocalComplement P Y := ⟨disjoint_iff.mp hMP_disj, sup_comm M P⟩
    have h_MP : (M.subgroupOf Y).IsComplement' (P.subgroupOf Y) :=
      hMP_loc.isComplement'_subgroupOf
    have hML₀_loc : M.IsLocalComplement L₀ Y := by
      refine ⟨disjoint_iff.mp (hML.disjoint.mono_right inf_le_left),
        le_antisymm (sup_le hMY hL₀Y) fun y hy ↦ ?_⟩
      obtain ⟨⟨m, l⟩, hml, -⟩ := hML.existsUnique y
      have hl_mem : (l : X) ∈ Y := by
        have hl_eq : (l : X) = (m : X)⁻¹ * y := eq_inv_mul_iff_mul_eq.mpr hml
        rw [hl_eq]
        exact Y.mul_mem (Y.inv_mem (hMY m.2)) hy
      rw [← hml]
      exact (M ⊔ L₀).mul_mem (Subgroup.mem_sup_left m.2)
        (Subgroup.mem_sup_right ⟨l.2, hl_mem⟩)
    have h_ML₀ : (M.subgroupOf Y).IsComplement' (L₀.subgroupOf Y) :=
      hML₀_loc.isComplement'_subgroupOf
    have hcop_MY : (Nat.card (M.subgroupOf Y)).Coprime (Nat.card (P.subgroupOf Y)) := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hMY).toEquiv,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPY).toEquiv]
      by_contra hncop
      obtain ⟨p, hp, hdvdM, hdvdP⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncop
      have hp_compl : p ∈ πᶜ := (isPiGroup_iff_prime_dvd_card.mp hM.isPiGroup) p hp hdvdM
      have hp_pi : p ∈ π := (isPiGroup_iff_prime_dvd_card.mp hP) p hp hdvdP
      exact hp_compl hp_pi
    obtain ⟨y, hy⟩ :
        ∃ y : Y, MulAut.conj y • (P.subgroupOf Y) = L₀.subgroupOf Y := by
      rcases hsolv with hM_solv | hQ_solv
      · have : Group.IsSolvable (M.subgroupOf Y) :=
          (MulEquiv.isSolvable_congr (Subgroup.subgroupOfEquivOfLe hMY)).mpr hM_solv
        exact h_MP.exists_conj_eq_of_isSolvable_left h_ML₀ hcop_MY
      · let qY : (Y ⧸ M.subgroupOf Y) →* (X ⧸ M) :=
          QuotientGroup.map (M.subgroupOf Y) M Y.subtype le_rfl
        have hqY_inj : Function.Injective qY := by
          rw [injective_iff_map_eq_one]
          intro q hq
          obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (M.subgroupOf Y) q
          change ((y : X) : X ⧸ M) = 1 at hq
          rw [QuotientGroup.eq_one_iff] at hq
          rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
          exact hq
        have hYM_solv : Group.IsSolvable (Y ⧸ M.subgroupOf Y) :=
          Group.isSolvable_of_isSolvable_injective hqY_inj
        have : Group.IsSolvable (P.subgroupOf Y) :=
          (MulEquiv.isSolvable_congr h_MP.symm.QuotientMulEquiv).mp hYM_solv
        exact h_MP.exists_conj_eq_of_isSolvable_right h_ML₀ hcop_MY
    have hy' : (MulAut.conj (y : X) • P).subgroupOf Y = L₀.subgroupOf Y := by
      rw [← Subgroup.conj_smul_subgroupOf hPY y]
      exact hy
    have hmap : MulAut.conj (y : X) • P = L₀ := by
      have h1 := congrArg (Subgroup.map Y.subtype) hy'
      rwa [Subgroup.map_subgroupOf_eq_of_le (Subgroup.conj_smul_le_of_le hPY y),
        Subgroup.map_subgroupOf_eq_of_le hL₀Y] at h1
    refine ⟨MulAut.conj (y : X)⁻¹ • L, hL.conj_smul (y : X)⁻¹, fun p hp ↦ ?_⟩
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv]
    have hp' : MulAut.conj (y : X) p ∈ MulAut.conj (y : X) • P :=
      Subgroup.smul_mem_pointwise_smul p (MulAut.conj (y : X)) P hp
    have hle : MulAut.conj (y : X) • P ≤ L := hmap ▸ (inf_le_left : L ⊓ Y ≤ L)
    exact hle hp'
  · obtain ⟨g₁, hg₁⟩ := hconj_L H₁ h₁
    obtain ⟨g₂, hg₂⟩ := hconj_L H₂ h₂
    refine ⟨g₂ * g₁⁻¹, ?_⟩
    rw [map_mul, mul_smul, map_inv, ← hg₁, inv_smul_smul, hg₂]

/-- Equivalent `Group.SatisfiesPiSylow` form of `hasDPiProperty_of_normal_isHallPiSubgroup_compl`:
if a finite group `X` has a normal Hall $\pi'$-subgroup `M ◁ X`, then `Group.SatisfiesPiSylow π X`.
-/
theorem satisfiesPiSylow_of_normal_isHallPiSubgroup_compl {X : Type*} [Group X] [Finite X]
    (π : Set ℕ) {M : Subgroup X} [M.Normal] (hM : M.IsHallPiSubgroup πᶜ) :
    Group.SatisfiesPiSylow π X :=
  hasDPiProperty_iff_satisfiesPiSylow.mp
    (hasDPiProperty_of_normal_isHallPiSubgroup_compl π hM)

end NormalHallComplementCriterion

/-! ### 3. Hall $\pi$-subgroups of trifactorized groups -/

section Trifactorized

/-- If a finite group `G = K C = K D = D C` is trifactorized with `K ◁ G` and `G`, `C`, `D` satisfy
the $D_\pi$-property, then there exist Hall $\pi$-subgroups `G_π ≤ G`, `K_π ≤ K`, `C_π ≤ C`,
`D_π ≤ D` forming a local trifactorization `G_π = K_π C_π = K_π D_π = D_π C_π`. -/
theorem exists_hallPiSubgroups_of_isTrifactorization {G : Type*} [Group G] [Finite G]
    (π : Set ℕ) {K C D : Subgroup G} [K.Normal] (hKCD : K.IsTrifactorization C D)
    (hG : HasDPiProperty π G) (hC : HasDPiProperty π C) (hD : HasDPiProperty π D) :
    ∃ G_π K_π C_π D_π : Subgroup G,
      G_π.IsHallPiSubgroup π ∧
      K_π ≤ K ∧ (K_π.subgroupOf K).IsHallPiSubgroup π ∧
      C_π ≤ C ∧ (C_π.subgroupOf C).IsHallPiSubgroup π ∧
      D_π ≤ D ∧ (D_π.subgroupOf D).IsHallPiSubgroup π ∧
      K_π.IsLocalTrifactorization C_π D_π G_π :=
  hKCD.exists_isHallPiSubgroup_isLocalTrifactorization π
    hG.satisfiesPiSylow hC.satisfiesPiSylow hD.satisfiesPiSylow

end Trifactorized

/-! ### 4. Domain-authentic non-vacuity witness -/

section Witnesses

/-- Domain-authentic non-vacuity witness for `hasDPiProperty_of_normal_isHallPiSubgroup_compl`:
the alternating group `alternatingGroup (Fin 3)` is a nontrivial proper normal Hall
$\{2\}^c$-subgroup of the nontrivial non-abelian finite group `Equiv.Perm (Fin 3)`, and hence
`Equiv.Perm (Fin 3)` satisfies `HasDPiProperty {2}`. -/
theorem permFinThree_alternating_hasDPiProperty_witness :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      ¬ IsMulCommutative (Equiv.Perm (Fin 3)) ∧
      (alternatingGroup (Fin 3)).Normal ∧
      alternatingGroup (Fin 3) ≠ ⊥ ∧
      alternatingGroup (Fin 3) ≠ ⊤ ∧
      (alternatingGroup (Fin 3)).IsHallPiSubgroup ({2}ᶜ : Set ℕ) ∧
      HasDPiProperty ({2} : Set ℕ) (Equiv.Perm (Fin 3)) := by
  have hnt : Nontrivial (Equiv.Perm (Fin 3)) := ⟨1, Equiv.swap 0 1, by decide⟩
  have hnc : ¬ IsMulCommutative (Equiv.Perm (Fin 3)) := by
    intro hcomm
    have heq :
        Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 =
          Equiv.swap 1 2 * Equiv.swap 0 1 :=
      mul_comm' _ _
    revert heq
    decide
  have hnorm : (alternatingGroup (Fin 3)).Normal := inferInstance
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide
  have hidxA3 : (alternatingGroup (Fin 3)).index = 2 := alternatingGroup.index_eq_two
  have hcardA3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    have hmul := (alternatingGroup (Fin 3)).card_mul_index
    rw [hidxA3, hcardS3] at hmul
    omega
  have hne_bot : alternatingGroup (Fin 3) ≠ ⊥ := by
    intro hbot
    rw [hbot, Subgroup.card_bot] at hcardA3
    omega
  have hne_top : alternatingGroup (Fin 3) ≠ ⊤ := by
    intro htop
    rw [htop, Subgroup.index_top] at hidxA3
    omega
  have hhall : (alternatingGroup (Fin 3)).IsHallPiSubgroup ({2}ᶜ : Set ℕ) := by
    rw [Subgroup.isHallPiSubgroup_iff_of_finite, isPiGroup_iff_prime_dvd_card]
    refine ⟨fun p _ hdvd hp2 ↦ ?_, fun p hp hp2 hdvd ↦ hp2 ?_⟩
    · have hp_eq : p = 2 := Set.mem_singleton_iff.mp hp2
      rw [hp_eq, hcardA3] at hdvd
      omega
    · rw [hidxA3] at hdvd
      exact Set.mem_singleton_iff.mpr ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left
        hp.ne_one)
  exact ⟨hnt, hnc, hnorm, hne_bot, hne_top, hhall,
    hasDPiProperty_of_normal_isHallPiSubgroup_compl ({2} : Set ℕ) hhall⟩

end Witnesses

end Papers.arxiv_2606_29295
