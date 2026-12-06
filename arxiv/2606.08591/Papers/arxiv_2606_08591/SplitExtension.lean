module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashun Kumar, "On the normal subgroups of
   a split extension", arXiv:2606.08591v1, https://arxiv.org/abs/2606.08591v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Solvable
public import Papers.arxiv_2606_08591.NormalCriteria

import Mathlib.GroupTheory.PGroup
import PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder

/-!
# Classification of Normal Subgroups of a Coprime Split Extension

This module formalizes the main theorem of Section 2 of Prashun Kumar, *On the normal subgroups of
a split extension* (`arXiv:2606.08591v1`), classifying all normal subgroups of `G = N ⋊[φ] Q` when
`N` and `Q` are finite groups of coprime order (`Nat.Coprime (Nat.card N) (Nat.card Q)`).

`thm_normal_subgroup_of_split_extension` and `thm_normal_subgroup_of_split_extension_forward` hold
for arbitrary finite coprime groups `N` and `Q`, discharging
`Group.IsSolvable N ∨ Group.IsSolvable Q` via `PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder`
(Feit-Thompson odd-order theorem), while `thm_normal_subgroup_of_split_extension_of_solvable`
provides the standard-Lean-axioms specialization used in Sections 3 and 4.

## Main declarations

* `Papers.«arxiv-2606.08591».thm_normal_subgroup_of_split_extension_of_solvable`: standard-Lean-
  axioms classification of normal subgroups of `N ⋊[φ] Q` under
  `Nat.Coprime (Nat.card N) (Nat.card Q)` and `Group.IsSolvable N ∨ Group.IsSolvable Q`.
* `Papers.«arxiv-2606.08591».thm_normal_subgroup_of_split_extension`: classification of normal
  subgroups of `N ⋊[φ] Q` for arbitrary finite groups `N` and `Q` of coprime order.
* `Papers.«arxiv-2606.08591».thm_normal_subgroup_of_split_extension_forward`: verbatim forward
  trichotomy from `S.Normal` for arbitrary finite coprime `N` and `Q`, in which the second branch
  states `S ≤ (centralizerInQ φ).map inr`.
* `Papers.«arxiv-2606.08591».nonvacuity_split_extension_all_three_branches`: concrete non-abelian
  coprime split extension `C_3 ⋊ C_4` simultaneously exhibiting nontrivial proper normal subgroups
  in all three branches of the classification.

## Source correspondence

* Theorem 2.3 (`On_the_normal_subgroups_of_a_split_extension.tex:210-219`, Main Result) →
  `thm_normal_subgroup_of_split_extension`, `thm_normal_subgroup_of_split_extension_forward`
  (with standard-Lean-axioms specialization `thm_normal_subgroup_of_split_extension_of_solvable`)

## Formalization notes

* In Theorem 2.3 (`On_the_normal_subgroups_of_a_split_extension.tex:215-218`), the converse of
  branch `(ii)` requires the subgroup `Q' ≤ C_Q(N)` to also be normal in `Q` when `C_Q(N)` is
  non-abelian (see `counterexample_split_extension_centralizer_not_normal` in `NormalCriteria.lean`
  and `README.md#formalization-notes`). Both equivalence theorems formalize branch `(ii)` as
  `∃ Q' : Subgroup Q, S = Q'.map inr ∧ Q' ≤ centralizerInQ φ ∧ Q'.Normal`, avoiding any circular
  reference to `S.Normal`, while `thm_normal_subgroup_of_split_extension_forward` records the
  verbatim forward implication.
-/

public section

namespace Papers.arxiv_2606_08591

open SemidirectProduct
open scoped commutatorElement

section CoprimeTransversalEngine

variable {N Q : Type*} [Group N] [Group Q] [Finite N] [Finite Q] {φ : Q →* MulAut N}

omit [Finite N] [Finite Q] in
private lemma mem_inl_and_inr_of_normal_of_coprime
    (hcop : Nat.Coprime (Nat.card N) (Nat.card Q))
    {S : Subgroup (N ⋊[φ] Q)} (hS : S.Normal) {s : N ⋊[φ] Q} (hs : s ∈ S) :
    s.left ∈ S.comap inl ∧ s.right ∈ S.comap inr := by
  let N' : Subgroup N := S.comap inl
  have hN'_G : (N'.map (inl : N →* N ⋊[φ] Q)).Normal := by
    have heq : N'.map inl = S ⊓ (⊤ : Subgroup N).map inl := by
      rw [Subgroup.map_comap_eq, MonoidHom.range_eq_map, inf_comm]
    rw [heq]
    have _ : ((⊤ : Subgroup N).map (inl : N →* N ⋊[φ] Q)).Normal := normal_map_inl_top
    exact Subgroup.normal_inf_normal S ((⊤ : Subgroup N).map inl)
  obtain ⟨hN'_norm, hN'_act⟩ := (normal_map_inl_iff N').mp hN'_G
  let φ_bar : Q →* MulAut (N ⧸ N') :=
    { toFun := fun q ↦
        { toEquiv := QuotientGroup.congr N' N' (φ q) (by
            ext n
            simp only [Subgroup.mem_map]
            exact ⟨fun ⟨m, hm, hmeq⟩ ↦ hmeq ▸ hN'_act q m hm,
              fun hn ↦ ⟨(φ q)⁻¹ n, by simpa using hN'_act q⁻¹ n hn, by simp⟩⟩)
          map_mul' := fun x y ↦ Quotient.inductionOn₂' x y fun _ _ ↦ by simp }
      map_one' := by ext x; induction x using Quotient.inductionOn'; simp
      map_mul' := fun _ _ ↦ by ext x; induction x using Quotient.inductionOn'; simp }
  let π : N ⋊[φ] Q →* (N ⧸ N') ⋊[φ_bar] Q :=
    SemidirectProduct.map (QuotientGroup.mk' N') (MonoidHom.id Q) fun q ↦ by ext n; simp [φ_bar]
  have hπ_surj : Function.Surjective π := fun ⟨x, q⟩ ↦ by
    obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective N' x
    exact ⟨⟨n, q⟩, rfl⟩
  let S_bar : Subgroup ((N ⧸ N') ⋊[φ_bar] Q) := S.map π
  have _ : S_bar.Normal := Subgroup.Normal.map hS π hπ_surj
  have hdisj : Disjoint ((⊤ : Subgroup (N ⧸ N')).map inl) S_bar := by
    rw [Subgroup.disjoint_def]
    rintro _ ⟨x, -, rfl⟩ ⟨y, hyS, hy_eq⟩
    obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective N' x
    have hyr : y.right = 1 := by simpa [π] using congr_arg SemidirectProduct.right hy_eq
    have hyl : (y.left : N ⧸ N') = (n : N ⧸ N') := by
      simpa [π] using congr_arg SemidirectProduct.left hy_eq
    have hdiff : y.left⁻¹ * n ∈ N' := QuotientGroup.eq.mp hyl
    have hmem_s : inl n ∈ S := by
      have hy_eq' : y = inl y.left := by ext <;> simp [hyr]
      have hylS : inl y.left ∈ S := hy_eq' ▸ hyS
      have hdiffS : inl (y.left⁻¹ * n) ∈ S := hdiff
      simpa [← map_mul] using S.mul_mem hylS hdiffS
    have hnN' : n ∈ N' := hmem_s
    simp [(QuotientGroup.eq_one_iff n).mpr hnN']
  have hcomm_bar : ∀ y ∈ S_bar, Commute (inl y.left : (N ⧸ N') ⋊[φ_bar] Q) (inr y.right) := by
    intro y hy
    have _ : ((⊤ : Subgroup (N ⧸ N')).map (inl : (N ⧸ N') →* (N ⧸ N') ⋊[φ_bar] Q)).Normal :=
      normal_map_inl_top
    have hcomm_sub : ⁅(⊤ : Subgroup (N ⧸ N')).map inl, S_bar⁆ = ⊥ :=
      Subgroup.commutator_eq_bot_of_disjoint hdisj
    have hcomm_y : Commute (inl y.left) y := by
      rw [← commutatorElement_eq_one_iff_commute, ← Subgroup.mem_bot, ← hcomm_sub]
      exact Subgroup.commutator_mem_commutator ⟨y.left, trivial, rfl⟩ hy
    have h1 : (inl y.left : (N ⧸ N') ⋊[φ_bar] Q) * (inl y.left * inr y.right) =
        inl y.left * (inr y.right * inl y.left) := by
      rw [inl_left_mul_inr_right, hcomm_y.eq, ← mul_assoc, inl_left_mul_inr_right]
    exact mul_left_cancel h1
  have hs_bar : π s ∈ S_bar := ⟨s, hs, rfl⟩
  have hpow : (π s) ^ Nat.card Q = inl ((π s).left ^ Nat.card Q) := by
    conv_lhs => rw [← inl_left_mul_inr_right (π s)]
    rw [(hcomm_bar (π s) hs_bar).mul_pow, ← map_pow, ← map_pow, pow_card_eq_one', map_one, mul_one]
  have hpow_mem : inl ((π s).left ^ Nat.card Q) ∈
      (⊤ : Subgroup (N ⧸ N')).map inl ⊓ S_bar :=
    ⟨⟨_, trivial, rfl⟩, hpow ▸ S_bar.pow_mem hs_bar (Nat.card Q)⟩
  rw [hdisj.eq_bot, Subgroup.mem_bot] at hpow_mem
  have hleft_pow_Q : (π s).left ^ Nat.card Q = 1 := inl_injective hpow_mem
  have hleft_pow_N : (π s).left ^ Nat.card (N ⧸ N') = 1 := pow_card_eq_one'
  have hcop_bar : Nat.Coprime (Nat.card (N ⧸ N')) (Nat.card Q) :=
    hcop.coprime_dvd_left (Subgroup.card_quotient_dvd_card N')
  have hleft_one : (π s).left = 1 :=
    orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop_bar.gcd_eq_one ▸
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hleft_pow_N) (orderOf_dvd_of_pow_eq_one hleft_pow_Q)))
  have hsL : s.left ∈ N' := (QuotientGroup.eq_one_iff s.left).mp (by simpa [π] using hleft_one)
  have hsR : s.right ∈ S.comap inr := by
    change inr s.right ∈ S
    have heq : (inl s.left : N ⋊[φ] Q)⁻¹ * (inl s.left * inr s.right) = inr s.right :=
      inv_mul_cancel_left _ _
    rw [inl_left_mul_inr_right] at heq
    exact heq ▸ S.mul_mem (S.inv_mem hsL) hs
  exact ⟨hsL, hsR⟩

/-- Conjugacy of complements in a coprime semidirect product `A ⋊[θ] H` when `A` is abelian,
proved directly via norm averaging of the `1`-cocycle `h ↦ (g h).left`. -/
private lemma exists_conj_eq_inr_of_isMulCommutative
    {A H : Type*} [hGA : Group A] [Group H] [Finite A] [Finite H] [IsMulCommutative A]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card H)) (θ : H →* MulAut A)
    (g : H →* A ⋊[θ] H) (hg : ∀ h : H, (g h).right = h) :
    ∃ a : A, ∀ h : H, inl a * g h * (inl a)⁻¹ = inr h := by
  by_cases hA1 : Nat.card A ≤ 1
  · have _ : Subsingleton A := Finite.card_le_one_iff_subsingleton.mp hA1
    exact ⟨1, fun h ↦ SemidirectProduct.ext (Subsingleton.elim _ _) (by simpa using hg h)⟩
  · push Not at hA1
    let _ : CommGroup A := { hGA with mul_comm := mul_comm' }
    let _ : Fintype H := Fintype.ofFinite H
    let b : H → A := fun h ↦ (g h).left
    have hcoc : ∀ h₁ h₂ : H, b (h₁ * h₂) = b h₁ * θ h₁ (b h₂) := fun h₁ h₂ ↦ by simp [b, hg h₁]
    let c : A := ∏ h : H, b h
    have hc_rel : ∀ h₀ : H, b h₀ ^ Fintype.card H * θ h₀ c = c := fun h₀ ↦
      calc
        b h₀ ^ Fintype.card H * θ h₀ c
            = (∏ _ : H, b h₀) * ∏ h : H, θ h₀ (b h) := by simp [c, Finset.prod_const]
        _ = ∏ h : H, (b h₀ * θ h₀ (b h)) := by rw [← Finset.prod_mul_distrib]
        _ = ∏ h : H, b (h₀ * h) := Finset.prod_congr rfl fun h _ ↦ (hcoc h₀ h).symm
        _ = c := Equiv.prod_comp (Equiv.mulLeft h₀) b
    obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop.symm hA1
    let a₀ : A := (c⁻¹) ^ u
    refine ⟨a₀, fun h ↦ SemidirectProduct.ext ?_ (by simp [hg h])⟩
    have hr : (inl a₀ * g h).right = h := by simp [hg h]
    simp only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply, inv_left, inv_one, hr,
      left_inr]
    change (c⁻¹) ^ u * b h * θ h (((c⁻¹) ^ u)⁻¹) = 1
    simp only [inv_pow, inv_inv, map_pow]
    rw [← inv_pow]
    have hpow_u : (b h ^ Fintype.card H) ^ u = b h := by
      rw [← Nat.card_eq_fintype_card, ← pow_mul, ← Nat.div_add_mod (Nat.card H * u) (Nat.card A),
        hu, pow_add, pow_mul, pow_card_eq_one', one_pow, one_mul, pow_one]
    have h2 : (c⁻¹) ^ u * (b h ^ Fintype.card H) ^ u * (θ h c) ^ u =
        (c⁻¹ * (b h ^ Fintype.card H * θ h c)) ^ u := by
      simp only [mul_pow]; ac_rfl
    calc
      (c⁻¹) ^ u * b h * (θ h c) ^ u
          = (c⁻¹) ^ u * (b h ^ Fintype.card H) ^ u * (θ h c) ^ u := by rw [hpow_u]
      _ = (c⁻¹ * (b h ^ Fintype.card H * θ h c)) ^ u := h2
      _ = 1 := by rw [hc_rel h, inv_mul_cancel, one_pow]

/-- Conjugacy of complements in `A ⋊[θ] H` when `A` is solvable (`Nat.Coprime |A| |H|`), by
strong induction on `Nat.card A` using the derived subgroup `commutator A`. -/
private lemma exists_conj_eq_inr_of_solvable_left :
    ∀ (m : ℕ) {A H : Type*} [Group A] [Group H] [Finite A] [Finite H] [Group.IsSolvable A],
      Nat.card A = m → Nat.Coprime (Nat.card A) (Nat.card H) →
      ∀ (θ : H →* MulAut A) (g : H →* A ⋊[θ] H), (∀ h : H, (g h).right = h) →
        ∃ a : A, ∀ h : H, inl a * g h * (inl a)⁻¹ = inr h := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro A H _ _ _ _ _ rfl hcop θ g hg
    by_cases hcommA : IsMulCommutative A
    · exact exists_conj_eq_inr_of_isMulCommutative hcop θ g hg
    · have _ : Nontrivial A := by
        by_contra hnot
        rw [not_nontrivial_iff_subsingleton] at hnot
        exact hcommA inferInstance
      let D : Subgroup A := commutator A
      have hD_lt : D < ⊤ := Group.IsSolvable.commutator_lt_top_of_nontrivial A
      have hD_char : D.Characteristic := inferInstance
      have hD_act : ∀ h : H, ∀ d ∈ D, θ h d ∈ D := fun h d hd ↦ by
        rw [← hD_char.fixed (θ h)⁻¹]
        simpa [Subgroup.mem_comap] using hd
      let θ_bar : H →* MulAut (A ⧸ D) :=
        { toFun := fun h ↦
            { toEquiv := QuotientGroup.congr D D (θ h) (by
                ext a
                simp only [Subgroup.mem_map]
                exact ⟨fun ⟨d, hd, hdeq⟩ ↦ hdeq ▸ hD_act h d hd,
                  fun ha ↦ ⟨(θ h)⁻¹ a, by simpa using hD_act h⁻¹ a ha, by simp⟩⟩)
              map_mul' := fun x y ↦ Quotient.inductionOn₂' x y fun _ _ ↦ by simp }
          map_one' := by
            ext x
            induction x using Quotient.inductionOn'
            simp
          map_mul' := fun _ _ ↦ by
            ext x
            induction x using Quotient.inductionOn'
            simp }
      let π : A ⋊[θ] H →* (A ⧸ D) ⋊[θ_bar] H :=
        SemidirectProduct.map (QuotientGroup.mk' D) (MonoidHom.id H) fun h ↦ by
          ext a
          simp [θ_bar]
      have hq_lt : Nat.card (A ⧸ D) < Nat.card A := by
        rw [← D.index_eq_card, ← D.index_mul_card]
        exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero D.index_ne_zero_of_finite)
          (D.one_lt_card_iff_ne_bot.mpr (mt (commutator_eq_bot_iff A).mp hcommA))
      have hcop_q : Nat.Coprime (Nat.card (A ⧸ D)) (Nat.card H) :=
        hcop.coprime_dvd_left (Subgroup.card_quotient_dvd_card D)
      obtain ⟨abar, habar⟩ := ih (Nat.card (A ⧸ D)) hq_lt rfl hcop_q θ_bar (π.comp g)
        (fun h ↦ by simpa [π] using hg h)
      obtain ⟨a₁, rfl⟩ := QuotientGroup.mk'_surjective D abar
      let g₁ : H →* A ⋊[θ] H :=
        { toFun := fun h ↦ inl a₁ * g h * (inl a₁)⁻¹
          map_one' := by simp
          map_mul' := fun _ _ ↦ by simp [map_mul, mul_assoc] }
      have hg₁_right : ∀ h : H, (g₁ h).right = h := fun h ↦ by simp [g₁, hg h]
      have hg₁_left : ∀ h : H, (g₁ h).left ∈ D := by
        intro h
        rw [← QuotientGroup.eq_one_iff]
        have hstep := congr_arg SemidirectProduct.left (habar h)
        have hmk : ∀ (q : H) (x : A), θ_bar q (x : A ⧸ D) = ((θ q x : A) : A ⧸ D) :=
          fun _ _ ↦ rfl
        simpa [π, g₁, hmk] using hstep
      let θ_D : H →* MulAut D :=
        { toFun := fun h ↦
            { toFun := fun d ↦ ⟨θ h d, hD_act h d d.2⟩
              invFun := fun d ↦ ⟨(θ h)⁻¹ d, by simpa using hD_act h⁻¹ d d.2⟩
              left_inv := fun d ↦ by ext; simp
              right_inv := fun d ↦ by ext; simp
              map_mul' := fun _ _ ↦ by ext; simp }
          map_one' := by ext d; simp
          map_mul' := fun _ _ ↦ by ext d; simp }
      have hθ_D_coe : ∀ (h : H) (d : D), ((θ_D h d : D) : A) = θ h d := fun _ _ ↦ rfl
      let g_D : H →* D ⋊[θ_D] H :=
        { toFun := fun h ↦ ⟨⟨(g₁ h).left, hg₁_left h⟩, h⟩
          map_one' := by ext <;> simp
          map_mul' := fun h₁ h₂ ↦ by
            ext
            · simp [θ_D, hg₁_right h₁]
            · simp }
      have hD_lt_card : Nat.card D < Nat.card A := by
        rw [← D.index_mul_card]
        exact lt_mul_of_one_lt_left Nat.card_pos (Subgroup.one_lt_index_of_ne_top hD_lt.ne_top)
      have hcop_D : Nat.Coprime (Nat.card D) (Nat.card H) :=
        hcop.coprime_dvd_left D.card_subgroup_dvd_card
      obtain ⟨a₂, ha₂⟩ := ih (Nat.card D) hD_lt_card rfl hcop_D θ_D g_D (fun _ ↦ rfl)
      refine ⟨(a₂ : A) * a₁, fun h ↦ ?_⟩
      have hstep : ((inl a₂ * g_D h * (inl a₂)⁻¹).left : A) = 1 :=
        congr_arg Subtype.val (congr_arg SemidirectProduct.left (ha₂ h))
      have hrD : (inl a₂ * g_D h).right = h := by simp [g_D]
      have hstep' : (a₂ : A) * (g₁ h).left * θ h (a₂ : A)⁻¹ = 1 := by
        simpa [mul_left, left_inl, right_inl, inv_left, inv_one, hrD, g_D, hθ_D_coe] using hstep
      have hg₁_left_eq : (g₁ h).left = a₁ * (g h).left * θ h a₁⁻¹ := by
        have hr₁ : (inl a₁ * g h).right = h := by simp [hg h]
        simp [g₁, mul_left, left_inl, right_inl, inv_left, inv_one, hr₁]
      ext
      · have hrA : (inl ((a₂ : A) * a₁) * g h).right = h := by simp [hg h]
        simp only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply, inv_left,
          inv_one, hrA, left_inr]
        calc
          (a₂ : A) * a₁ * (g h).left * θ h ((a₂ : A) * a₁)⁻¹
              = (a₂ : A) * (a₁ * (g h).left * θ h a₁⁻¹) * θ h (a₂ : A)⁻¹ := by
                simp only [mul_inv_rev, map_mul, mul_assoc]
          _ = (a₂ : A) * (g₁ h).left * θ h (a₂ : A)⁻¹ := by rw [← hg₁_left_eq]
          _ = 1 := hstep'
      · simp [hg h]

private lemma containsTransversal_centralizerInN_of_solvable_left
    (hcop : Nat.Coprime (Nat.card N) (Nat.card Q)) [Group.IsSolvable N]
    {N' : Subgroup N} {Q' : Subgroup Q}
    (hact : ∀ q ∈ Q', ∀ n ∈ N', φ q n ∈ N')
    (hcomm : ∀ (n : N) (q : Q'), n * (φ q n)⁻¹ ∈ N') :
    ContainsTransversal N' (centralizerInN φ Q') := by
  rw [containsTransversal_iff_forall_exists]
  intro t
  let ψ : Q' →* MulAut N' :=
    { toFun := fun q ↦
        { toFun := fun n ↦ ⟨φ q n, hact q q.2 n n.2⟩
          invFun := fun n ↦ ⟨(φ q)⁻¹ n, by simpa using hact q⁻¹ (Q'.inv_mem q.2) n n.2⟩
          left_inv := fun n ↦ by ext; simp
          right_inv := fun n ↦ by ext; simp
          map_mul' := fun _ _ ↦ by ext; simp }
      map_one' := by ext n; simp
      map_mul' := fun _ _ ↦ by ext n; simp }
  have hψ_coe : ∀ (q : Q') (n : N'), ((ψ q n : N') : N) = φ q n := fun _ _ ↦ rfl
  let g : Q' →* N' ⋊[ψ] Q' :=
    { toFun := fun q ↦ ⟨⟨t * (φ q t)⁻¹, hcomm t q⟩, q⟩
      map_one' := by ext <;> simp
      map_mul' := fun q₁ q₂ ↦ by
        ext
        · change t * (φ (q₁.1 * q₂.1) t)⁻¹ = (t * (φ q₁.1 t)⁻¹) * φ q₁.1 (t * (φ q₂.1 t)⁻¹)
          simp only [map_mul, MulAut.mul_apply, map_inv]
          group
        · simp }
  have hcop' : Nat.Coprime (Nat.card N') (Nat.card Q') :=
    (hcop.coprime_dvd_left N'.card_subgroup_dvd_card).coprime_dvd_right Q'.card_subgroup_dvd_card
  obtain ⟨a, ha⟩ := exists_conj_eq_inr_of_solvable_left (Nat.card N') rfl hcop' ψ g (fun _ ↦ rfl)
  refine ⟨(a : N)⁻¹, N'.inv_mem a.2, (mem_centralizerInN φ).mpr fun q hq ↦ ?_⟩
  rw [inv_inv]
  have hstep : ((inl a * g ⟨q, hq⟩ * (inl a)⁻¹).left : N) = 1 :=
    congr_arg Subtype.val (congr_arg SemidirectProduct.left (ha ⟨q, hq⟩))
  have hr : (inl a * g ⟨q, hq⟩).right = ⟨q, hq⟩ := by simp [g]
  have hmul : (a : N) * (t * (φ q t)⁻¹) * (φ q a)⁻¹ = 1 := by
    simpa [mul_left, left_inl, right_inl, inv_left, inv_one, hr, g, hψ_coe] using hstep
  have h1 : (a : N) * t * (φ q t)⁻¹ * (φ q a)⁻¹ = 1 := by simpa [mul_assoc] using hmul
  calc
    φ q ((a : N) * t) = φ q a * φ q t := map_mul _ _ _
    _ = ((a : N) * t * (φ q t)⁻¹ * (φ q a)⁻¹)⁻¹ * ((a : N) * t) := by group
    _ = (a : N) * t := by rw [h1, inv_one, one_mul]

/-- Fixed-point existence on a right coset `B • x₀` under a finite abelian group `H` of order
coprime to `Nat.card B`. -/
private lemma exists_fixed_coset_of_isMulCommutative :
    ∀ (m : ℕ) {N H : Type*} [Group N] [Group H] [Finite N] [Finite H] [IsMulCommutative H],
      Nat.card H = m → ∀ (B : Subgroup N) (ψ : H →* MulAut N),
      Nat.Coprime (Nat.card B) (Nat.card H) →
      (∀ h : H, ∀ x ∈ B, ψ h x ∈ B) →
      (∀ (x : N) (h : H), x * (ψ h x)⁻¹ ∈ B) →
      ∀ x₀ : N, ∃ a ∈ B, ∀ h : H, ψ h (a * x₀) = a * x₀ := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro N H _ _ _ _ _ rfl B ψ hcop B_act B_comm x₀
    by_cases hH1 : Nat.card H ≤ 1
    · have _ : Subsingleton H := Finite.card_le_one_iff_subsingleton.mp hH1
      refine ⟨1, B.one_mem, fun h ↦ ?_⟩
      rw [Subsingleton.elim h 1]; simp
    · push Not at hH1
      have _ : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp hH1
      obtain ⟨h₀, hh₀⟩ := exists_ne (1 : H)
      let p := (orderOf h₀).minFac
      have hp : p.Prime := Nat.minFac_prime (mt orderOf_eq_one_iff.mp hh₀)
      have _ : Fact p.Prime := ⟨hp⟩
      let d := orderOf h₀ / p
      let g : H := h₀ ^ d
      have hg_ord : orderOf g = p := by
        dsimp only [g, d]
        rw [orderOf_pow, Nat.gcd_eq_right (Nat.div_dvd_of_dvd (Nat.minFac_dvd _)),
          Nat.div_div_self (Nat.minFac_dvd _) (orderOf_pos h₀).ne']
      let K : Subgroup H := Subgroup.zpowers g
      have hK_card : Nat.card K = p := by rw [Nat.card_zpowers, hg_ord]
      have hK_pgroup : IsPGroup p K :=
        IsPGroup.of_card (by simpa using hK_card : Nat.card K = p ^ 1)
      let smulKB : K → B → B := fun k a ↦
        ⟨ψ k (a * x₀) * x₀⁻¹, by
          have h1 : ψ k a ∈ B := B_act k a a.2
          have h2 : ψ k x₀ * x₀⁻¹ ∈ B := by simpa [mul_assoc] using B.inv_mem (B_comm x₀ k)
          simpa [map_mul, mul_assoc] using B.mul_mem h1 h2⟩
      let _ : MulAction K B :=
        { smul := smulKB
          one_smul := fun a ↦ by
            change smulKB 1 a = a; exact Subtype.ext (by simp [smulKB])
          mul_smul := fun k₁ k₂ a ↦ by
            change smulKB (k₁ * k₂) a = smulKB k₁ (smulKB k₂ a)
            exact Subtype.ext (by simp [smulKB, map_mul, mul_assoc]) }
      have hmod : Nat.card B ≡ Nat.card (MulAction.fixedPoints K B) [MOD p] :=
        hK_pgroup.card_modEq_card_fixedPoints B
      have hnot_dvd : ¬ p ∣ Nat.card B := fun hdvd ↦
        hp.not_dvd_one (hcop.gcd_eq_one ▸
          Nat.dvd_gcd hdvd (hK_card ▸ K.card_subgroup_dvd_card))
      have hfix_pos : 0 < Nat.card (MulAction.fixedPoints K B) := by
        by_contra h0
        push Not at h0
        rw [Nat.eq_zero_of_le_zero h0, Nat.ModEq, Nat.zero_mod] at hmod
        exact hnot_dvd (Nat.dvd_of_mod_eq_zero hmod)
      obtain ⟨⟨a₁, ha₁_fix⟩⟩ := Finite.card_pos_iff.mp hfix_pos
      have ha₁_prop : ∀ k : K, ψ k (a₁ * x₀) = a₁ * x₀ := fun k ↦ by
        have h := congr_arg Subtype.val (ha₁_fix k)
        exact mul_inv_eq_iff_eq_mul.mp h
      let C_K : Subgroup N := centralizerInN ψ K
      have hCK_act : ∀ h : H, ∀ y ∈ C_K, ψ h y ∈ C_K := by
        intro h y hy
        rw [mem_centralizerInN] at hy ⊢
        intro k hk
        calc
          ψ k (ψ h y) = ψ (k * h) y := by simp
          _ = ψ (h * k) y := by rw [mul_comm']
          _ = ψ h (ψ k y) := by simp
          _ = ψ h y := by rw [hy k hk]
      have _ : K.Normal := ⟨fun n hn x ↦ by simpa [mul_comm' x n, mul_assoc] using hn⟩
      have _ : IsMulCommutative (H ⧸ K) :=
        ⟨⟨fun x y ↦ Quotient.inductionOn₂' x y fun a b ↦
          congr_arg (QuotientGroup.mk' K) (mul_comm' a b)⟩⟩
      let ψ_bar : H ⧸ K →* MulAut C_K :=
        QuotientGroup.lift K
          { toFun := fun h ↦
              { toFun := fun y ↦ ⟨ψ h y, hCK_act h y y.2⟩
                invFun := fun y ↦ ⟨(ψ h)⁻¹ y, by simpa using hCK_act h⁻¹ y y.2⟩
                left_inv := fun y ↦ by ext; simp
                right_inv := fun y ↦ by ext; simp
                map_mul' := fun _ _ ↦ by ext; simp }
            map_one' := by ext y; simp
            map_mul' := fun _ _ ↦ by ext y; simp }
          (fun k hk ↦ by ext y; exact (mem_centralizerInN ψ).mp y.2 k hk)
      let B_K : Subgroup C_K := B.subgroupOf C_K
      have hBK_card : Nat.card B_K ∣ Nat.card B := by
        have heq : Nat.card B_K = Nat.card (B_K.map C_K.subtype) :=
          Nat.card_congr (B_K.equivMapOfInjective C_K.subtype C_K.subtype_injective).toEquiv
        rw [heq]
        refine Subgroup.card_dvd_of_le ?_
        rintro _ ⟨y, hy, rfl⟩
        exact hy
      have hq_lt : Nat.card (H ⧸ K) < Nat.card H := by
        rw [← K.index_eq_card, ← K.index_mul_card]
        exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero K.index_ne_zero_of_finite)
          (K.one_lt_card_iff_ne_bot.mpr (by
            rw [← Subgroup.one_lt_card_iff_ne_bot, hK_card]; exact hp.one_lt))
      have hcop_q : Nat.Coprime (Nat.card B_K) (Nat.card (H ⧸ K)) :=
        (hcop.coprime_dvd_left hBK_card).coprime_dvd_right (Subgroup.card_quotient_dvd_card K)
      let y₀ : C_K := ⟨a₁ * x₀, (mem_centralizerInN ψ).mpr fun k hk ↦ ha₁_prop ⟨k, hk⟩⟩
      obtain ⟨a₂, ha₂_mem, ha₂_fix⟩ := ih (Nat.card (H ⧸ K)) hq_lt rfl B_K ψ_bar hcop_q
        (fun hbar y hy ↦ by
          obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective K hbar; exact B_act h y hy)
        (fun y hbar ↦ by
          obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective K hbar; exact B_comm y h)
        y₀
      refine ⟨(a₂ : N) * (a₁ : N), B.mul_mem ha₂_mem a₁.2, fun h ↦ ?_⟩
      have hstep := congr_arg Subtype.val (ha₂_fix (QuotientGroup.mk' K h))
      simpa [y₀, ψ_bar, mul_assoc] using hstep

private lemma containsTransversal_centralizerInN_of_solvable_right :
    ∀ (k : ℕ) {N Q : Type*} [Group N] [Group Q] [Finite N] [Finite Q]
      {φ : Q →* MulAut N} {N' : Subgroup N} {Q' : Subgroup Q} [Group.IsSolvable Q'],
      Nat.card Q' = k → Nat.Coprime (Nat.card N') (Nat.card Q') →
      (∀ q ∈ Q', ∀ n ∈ N', φ q n ∈ N') →
      (∀ (n : N) (q : Q'), n * (φ q n)⁻¹ ∈ N') →
      ContainsTransversal N' (centralizerInN φ Q') := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro N Q _ _ _ _ φ N' Q' _ rfl hcop hact hcomm
    by_cases hQ1 : Nat.card Q' ≤ 1
    · rw [containsTransversal_iff_forall_exists]
      intro t
      have _ : Subsingleton Q' := Finite.card_le_one_iff_subsingleton.mp hQ1
      refine ⟨1, N'.one_mem, (mem_centralizerInN φ).mpr fun q hq ↦ ?_⟩
      have hq1 : (⟨q, hq⟩ : Q') = 1 := Subsingleton.elim _ _
      have hq1' : q = 1 := congr_arg Subtype.val hq1
      subst hq1'
      simp
    · push Not at hQ1
      have _ : Nontrivial Q' := Finite.one_lt_card_iff_nontrivial.mp hQ1
      let D : Subgroup Q' := commutator Q'
      have hD_lt : D < ⊤ := Group.IsSolvable.commutator_lt_top_of_nontrivial Q'
      let D' : Subgroup Q := D.map Q'.subtype
      have hD'_le : D' ≤ Q' := Subgroup.map_subtype_le D
      have _ : Group.IsSolvable D' :=
        Group.isSolvable_of_surjective
          (f := (D.equivMapOfInjective Q'.subtype Q'.subtype_injective).toMonoidHom)
          (D.equivMapOfInjective Q'.subtype Q'.subtype_injective).surjective
      have hD'_card : Nat.card D' = Nat.card D :=
        Nat.card_congr (D.equivMapOfInjective Q'.subtype Q'.subtype_injective).symm.toEquiv
      have hD'_lt : Nat.card D' < Nat.card Q' := by
        rw [hD'_card, ← D.index_mul_card]
        exact lt_mul_of_one_lt_left Nat.card_pos (Subgroup.one_lt_index_of_ne_top hD_lt.ne_top)
      have hcop_D' : Nat.Coprime (Nat.card N') (Nat.card D') :=
        hcop.coprime_dvd_right (Subgroup.card_dvd_of_le hD'_le)
      have htrans_D' : ContainsTransversal N' (centralizerInN φ D') :=
        ih (Nat.card D') hD'_lt rfl hcop_D'
          (fun q hq n hn ↦ hact q (hD'_le hq) n hn)
          (fun n q ↦ hcomm n ⟨q.1, hD'_le q.2⟩)
      let C : Subgroup N := centralizerInN φ D'
      have hD'_norm : ∀ q ∈ Q', ∀ d ∈ D', q * d * q⁻¹ ∈ D' := by
        intro q hq d hd
        rcases hd with ⟨d₀, hd₀, rfl⟩
        have hc : (⟨q, hq⟩ : Q') * d₀ * (⟨q, hq⟩ : Q')⁻¹ ∈ D :=
          (inferInstance : D.Normal).conj_mem d₀ hd₀ ⟨q, hq⟩
        exact ⟨_, hc, rfl⟩
      have hC_act : ∀ q ∈ Q', ∀ c ∈ C, φ q c ∈ C := by
        intro q hq c hc
        rw [mem_centralizerInN] at hc ⊢
        intro d hd
        calc
          φ d (φ q c) = φ (d * q) c := by simp
          _ = φ (q * (q⁻¹ * d * q)) c := by group
          _ = φ q (φ (q⁻¹ * d * q) c) := by simp
          _ = φ q c := by rw [hc _ (by simpa using hD'_norm q⁻¹ (Q'.inv_mem hq) d hd)]
      let ψ : Q' ⧸ D →* MulAut C :=
        QuotientGroup.lift D
          { toFun := fun q ↦
              { toFun := fun c ↦ ⟨φ q c, hC_act q q.2 c c.2⟩
                invFun := fun c ↦ ⟨(φ q)⁻¹ c, by simpa using hC_act q⁻¹ (Q'.inv_mem q.2) c c.2⟩
                left_inv := fun c ↦ by ext; simp
                right_inv := fun c ↦ by ext; simp
                map_mul' := fun _ _ ↦ by ext; simp }
            map_one' := by ext c; simp
            map_mul' := fun _ _ ↦ by ext c; simp }
          (fun d hd ↦ by ext c; exact (mem_centralizerInN φ).mp c.2 d ⟨d, hd, rfl⟩)
      let B : Subgroup C := N'.subgroupOf C
      have hB_card : Nat.card B ∣ Nat.card N' := by
        have heq : Nat.card B = Nat.card (B.map C.subtype) :=
          Nat.card_congr (B.equivMapOfInjective C.subtype C.subtype_injective).toEquiv
        rw [heq]
        refine Subgroup.card_dvd_of_le ?_
        rintro _ ⟨x, hx, rfl⟩
        exact hx
      have hcop_B : Nat.Coprime (Nat.card B) (Nat.card (Q' ⧸ D)) :=
        (hcop.coprime_dvd_left hB_card).coprime_dvd_right (Subgroup.card_quotient_dvd_card D)
      rw [containsTransversal_iff_forall_exists] at htrans_D' ⊢
      intro t
      obtain ⟨a₁, ha₁_N', ha₁_C⟩ := htrans_D' t
      let x₀ : C := ⟨a₁⁻¹ * t, ha₁_C⟩
      obtain ⟨a₂, ha₂_B, ha₂_fix⟩ := exists_fixed_coset_of_isMulCommutative (Nat.card (Q' ⧸ D)) rfl
        B ψ hcop_B
        (fun qbar x hx ↦ by
          obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective D qbar
          exact hact q q.2 x hx)
        (fun x qbar ↦ by
          obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective D qbar
          exact hcomm x q)
        x₀
      refine ⟨a₁ * (a₂ : N)⁻¹, N'.mul_mem ha₁_N' (N'.inv_mem ha₂_B),
        (mem_centralizerInN φ).mpr fun q hq ↦ ?_⟩
      have hstep := congr_arg Subtype.val (ha₂_fix (QuotientGroup.mk' D ⟨q, hq⟩))
      have heq : (a₁ * (a₂ : N)⁻¹)⁻¹ * t = (a₂ : N) * (a₁⁻¹ * t) := by group
      rw [heq]
      simpa [x₀, ψ] using hstep

/-- Classification of normal subgroups of `N ⋊[φ] Q` when `N` and `Q` are finite groups of coprime
order and at least one of `N` or `Q` is solvable: `S ≤ N ⋊[φ] Q` is normal if and only if
1. `S = N'.map inl` for a `Q`-invariant normal subgroup `N' ◁ N`,
2. `S = Q'.map inr` for a normal subgroup `Q' ◁ Q` contained in `C_Q(N)`, or
3. `S = N' ⋊ Q'` where `(N'.map inl).Normal`, `N'` contains a transversal of `C_N(Q')` in `N`, and
   `Q' ◁ Q`. -/
theorem thm_normal_subgroup_of_split_extension_of_solvable
    (hcop : Nat.Coprime (Nat.card N) (Nat.card Q))
    (hsolv : Group.IsSolvable N ∨ Group.IsSolvable Q)
    (S : Subgroup (N ⋊[φ] Q)) :
    S.Normal ↔
      (∃ N' : Subgroup N,
        S = N'.map (inl : N →* N ⋊[φ] Q) ∧ N'.Normal ∧ ∀ q : Q, ∀ n ∈ N', φ q n ∈ N') ∨
      (∃ Q' : Subgroup Q,
        S = Q'.map (inr : Q →* N ⋊[φ] Q) ∧ Q' ≤ centralizerInQ φ ∧ Q'.Normal) ∨
      (∃ (N' : Subgroup N) (Q' : Subgroup Q),
        S = semiProdSubgroup φ N' Q' ∧
        (N'.map (inl : N →* N ⋊[φ] Q)).Normal ∧
        ContainsTransversal N' (centralizerInN φ Q') ∧
        Q'.Normal) := by
  constructor
  · intro hS
    let N' : Subgroup N := S.comap inl
    let Q' : Subgroup Q := S.comap inr
    have hS_eq : S = semiProdSubgroup φ N' Q' := by
      refine le_antisymm (fun s hs ↦ ?_) ?_
      · obtain ⟨hsL, hsR⟩ := mem_inl_and_inr_of_normal_of_coprime hcop hS hs
        rw [← inl_left_mul_inr_right s]
        exact (semiProdSubgroup φ N' Q').mul_mem
          (inl_mem_semiProdSubgroup φ hsL) (inr_mem_semiProdSubgroup φ hsR)
      · rw [semiProdSubgroup_def]
        refine sup_le ?_ ?_
        · rintro _ ⟨n, hn, rfl⟩; exact hn
        · rintro _ ⟨q, hq, rfl⟩; exact hq
    have hN'_G : (N'.map (inl : N →* N ⋊[φ] Q)).Normal := by
      have heq : N'.map (inl : N →* N ⋊[φ] Q) = S ⊓ (⊤ : Subgroup N).map inl := by
        rw [Subgroup.map_comap_eq, MonoidHom.range_eq_map, inf_comm]
      rw [heq]
      have _ : ((⊤ : Subgroup N).map (inl : N →* N ⋊[φ] Q)).Normal := normal_map_inl_top
      exact Subgroup.normal_inf_normal S ((⊤ : Subgroup N).map inl)
    obtain ⟨hN'_norm, hN'_act⟩ := (normal_map_inl_iff N').mp hN'_G
    have hact : ∀ q ∈ Q', ∀ n ∈ N', φ q n ∈ N' := fun q _ n hn ↦ hN'_act q n hn
    obtain ⟨_, hQ'_norm, hNQ'⟩ := (cor_normal_subgroups hact).mp (hS_eq ▸ hS)
    by_cases hQ'_bot : Q' = ⊥
    · left
      refine ⟨N', ?_, hN'_norm, hN'_act⟩
      rw [hS_eq, hQ'_bot, semiProdSubgroup_bot_right]
    · by_cases hN'_bot : N' = ⊥
      · right; left
        have hS_inr : S = Q'.map (inr : Q →* N ⋊[φ] Q) := by
          rw [hS_eq, hN'_bot, semiProdSubgroup_bot_left]
        obtain ⟨hQ'_cent, _⟩ := (normal_map_inr_iff Q').mp (hS_inr ▸ hS)
        exact ⟨Q', hS_inr, hQ'_cent, hQ'_norm⟩
      · right; right
        have hcomm : ∀ (n : N) (q : Q'), n * (φ q n)⁻¹ ∈ N' := by
          intro n q
          have hm := Subgroup.commutator_le.mp hNQ' _ ⟨n, trivial, rfl⟩ _ ⟨q.1, q.2, rfl⟩
          rw [commutator_inl_inr] at hm
          rcases hm with ⟨m, hm, heq⟩
          rwa [inl_injective heq] at hm
        have htrans : ContainsTransversal N' (centralizerInN φ Q') := by
          rcases hsolv with hsolvN | hsolvQ
          · exact containsTransversal_centralizerInN_of_solvable_left hcop hact hcomm
          · have hcop' : Nat.Coprime (Nat.card N') (Nat.card Q') :=
              (hcop.coprime_dvd_left N'.card_subgroup_dvd_card).coprime_dvd_right
                Q'.card_subgroup_dvd_card
            exact containsTransversal_centralizerInN_of_solvable_right (Nat.card Q') rfl hcop'
              hact hcomm
        exact ⟨N', Q', hS_eq, hN'_G, htrans, hQ'_norm⟩
  · rintro (⟨N', rfl, hN'_norm, hN'_act⟩ | ⟨Q', rfl, hQ'_cent, hQ'_norm⟩ |
      ⟨N', Q', rfl, hN'_G, htrans, hQ'_norm⟩)
    · exact (normal_map_inl_iff N').mpr ⟨hN'_norm, hN'_act⟩
    · exact (normal_map_inr_iff Q').mpr ⟨hQ'_cent, hQ'_norm⟩
    · exact cor_complete_conjugates hQ'_norm hN'_G htrans

private lemma isSolvable_or_of_coprime
    (hcop : Nat.Coprime (Nat.card N) (Nat.card Q)) :
    Group.IsSolvable N ∨ Group.IsSolvable Q := by
  by_cases h2N : 2 ∣ Nat.card N
  · exact Or.inr (Group.isSolvable_of_not_two_dvd_natCard fun h2Q ↦
      Nat.not_coprime_of_dvd_of_dvd (by decide) h2N h2Q hcop)
  · exact Or.inl (Group.isSolvable_of_not_two_dvd_natCard h2N)

/-- Classification of normal subgroups of `N ⋊[φ] Q` for arbitrary finite groups `N` and `Q` of
coprime order (`Nat.Coprime (Nat.card N) (Nat.card Q)`), discharging solvability of at least one
factor via the Feit-Thompson odd-order theorem (`Group.isSolvable_of_not_two_dvd_natCard`). -/
theorem thm_normal_subgroup_of_split_extension
    (hcop : Nat.Coprime (Nat.card N) (Nat.card Q))
    (S : Subgroup (N ⋊[φ] Q)) :
    S.Normal ↔
      (∃ N' : Subgroup N,
        S = N'.map (inl : N →* N ⋊[φ] Q) ∧ N'.Normal ∧ ∀ q : Q, ∀ n ∈ N', φ q n ∈ N') ∨
      (∃ Q' : Subgroup Q,
        S = Q'.map (inr : Q →* N ⋊[φ] Q) ∧ Q' ≤ centralizerInQ φ ∧ Q'.Normal) ∨
      (∃ (N' : Subgroup N) (Q' : Subgroup Q),
        S = semiProdSubgroup φ N' Q' ∧
        (N'.map (inl : N →* N ⋊[φ] Q)).Normal ∧
        ContainsTransversal N' (centralizerInN φ Q') ∧
        Q'.Normal) :=
  thm_normal_subgroup_of_split_extension_of_solvable hcop (isSolvable_or_of_coprime hcop) S

/-- Verbatim forward direction for normal subgroups of a coprime split extension `N ⋊[φ] Q`
(`Nat.Coprime (Nat.card N) (Nat.card Q)`), in which the second branch states containment in
`C_Q(N)`. -/
theorem thm_normal_subgroup_of_split_extension_forward
    (hcop : Nat.Coprime (Nat.card N) (Nat.card Q))
    {S : Subgroup (N ⋊[φ] Q)} (hS : S.Normal) :
    (∃ N' : Subgroup N,
      S = N'.map (inl : N →* N ⋊[φ] Q) ∧ N'.Normal ∧ ∀ q : Q, ∀ n ∈ N', φ q n ∈ N') ∨
    S ≤ (centralizerInQ φ).map (inr : Q →* N ⋊[φ] Q) ∨
    (∃ (N' : Subgroup N) (Q' : Subgroup Q),
      S = semiProdSubgroup φ N' Q' ∧
      (N'.map (inl : N →* N ⋊[φ] Q)).Normal ∧
      ContainsTransversal N' (centralizerInN φ Q') ∧
      Q'.Normal) := by
  rcases (thm_normal_subgroup_of_split_extension hcop S).mp hS with
    h1 | ⟨Q', rfl, hc, -⟩ | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl (Subgroup.map_mono hc))
  · exact Or.inr (Or.inr h3)

end CoprimeTransversalEngine

section NonVacuity

/-- Concrete non-abelian coprime split extension `G = C_3 ⋊ C_4` of order `12` (`gcd(3, 4) = 1`)
that simultaneously possesses nontrivial proper normal subgroups realizing all three branches of
`thm_normal_subgroup_of_split_extension` and
`thm_normal_subgroup_of_split_extension_of_solvable`. -/
theorem nonvacuity_split_extension_all_three_branches :
    ∃ (hr : 2 ^ 4 ≡ 1 [MOD 3]),
      let φ := cGroupAction 3 4 2 hr
      let G := cGroupSemidirect 3 4 2 hr
      Nat.Coprime (Nat.card (Multiplicative (ZMod 3))) (Nat.card (Multiplicative (ZMod 4))) ∧
      ¬ IsMulCommutative G ∧
      (∃ S₁ : Subgroup G, S₁ ≠ ⊥ ∧ S₁ ≠ ⊤ ∧ S₁.Normal ∧
        ∃ N' : Subgroup (Multiplicative (ZMod 3)), S₁ = N'.map inl) ∧
      (∃ S₂ : Subgroup G, S₂ ≠ ⊥ ∧ S₂ ≠ ⊤ ∧ S₂.Normal ∧
        S₂ ≤ (centralizerInQ φ).map inr) ∧
      (∃ (N' : Subgroup (Multiplicative (ZMod 3))) (Q' : Subgroup (Multiplicative (ZMod 4))),
        N' ≠ ⊥ ∧ Q' ≠ ⊥ ∧ semiProdSubgroup φ N' Q' ≠ ⊤ ∧
        (semiProdSubgroup φ N' Q').Normal ∧
        ContainsTransversal N' (centralizerInN φ Q')) := by
  have hr : 2 ^ 4 ≡ 1 [MOD 3] := by decide
  refine ⟨hr, ?_⟩
  dsimp only
  let φ := cGroupAction 3 4 2 hr
  let G := cGroupSemidirect 3 4 2 hr
  have hcop : Nat.Coprime (Nat.card (Multiplicative (ZMod 3)))
      (Nat.card (Multiplicative (ZMod 4))) := by
    have h3 : Nat.card (Multiplicative (ZMod 3)) = 3 := by simp
    have h4 : Nat.card (Multiplicative (ZMod 4)) = 4 := by simp
    rw [h3, h4]; decide
  let q₂ : Multiplicative (ZMod 4) := Multiplicative.ofAdd (2 : ZMod 4)
  let Q' : Subgroup (Multiplicative (ZMod 4)) := Subgroup.zpowers q₂
  have hQ'_ne_bot : Q' ≠ ⊥ := by
    intro hbot
    have hmem : q₂ ∈ Q' := Subgroup.mem_zpowers q₂
    rw [hbot, Subgroup.mem_bot] at hmem
    have h1 : (2 : ZMod 4) = 0 := congr_arg Multiplicative.toAdd hmem
    revert h1; decide
  refine ⟨hcop, ?_, ?_, ?_, ?_⟩
  · intro hcomm
    have heq : cGroupGenX 3 4 2 hr * cGroupGenA 3 4 2 hr =
        cGroupGenA 3 4 2 hr * cGroupGenX 3 4 2 hr := mul_comm' _ _
    have hl := congr_arg (Multiplicative.toAdd ∘ SemidirectProduct.left) heq
    simp only [Function.comp_apply, cGroupGenX_def, cGroupGenA_def, mul_left, left_inr, right_inr,
      left_inl, one_mul, mul_one, map_one, toAdd_cGroupAction_apply, toAdd_ofAdd] at hl
    revert hl; decide
  · refine ⟨(⊤ : Subgroup (Multiplicative (ZMod 3))).map inl, ?_, ?_, normal_map_inl_top, ⊤, rfl⟩
    · intro hbot
      have hmem : (cGroupGenA 3 4 2 hr : G) ∈ (⊤ : Subgroup (Multiplicative (ZMod 3))).map inl :=
        ⟨Multiplicative.ofAdd 1, trivial, (cGroupGenA_def 3 4 2 hr).symm⟩
      rw [hbot, Subgroup.mem_bot] at hmem
      have h1 : (1 : ZMod 3) = 0 :=
        congr_arg Multiplicative.toAdd (inl_injective ((cGroupGenA_def 3 4 2 hr).symm.trans hmem))
      revert h1; decide
    · intro htop
      have hmem : (cGroupGenX 3 4 2 hr : G) ∈ (⊤ : Subgroup (Multiplicative (ZMod 3))).map inl := by
        rw [htop]; trivial
      rcases hmem with ⟨n, -, hn⟩
      have h1 : (0 : ZMod 4) = 1 := by
        simpa [cGroupGenX_def] using congr_arg (Multiplicative.toAdd ∘ SemidirectProduct.right) hn
      revert h1; decide
  · have hq₂_cent : q₂ ∈ centralizerInQ φ := by
      rw [mem_centralizerInQ]
      refine MulEquiv.ext fun a ↦ Multiplicative.toAdd.injective ?_
      dsimp only [φ, q₂]
      rw [toAdd_cGroupAction_apply, MulAut.one_apply, toAdd_ofAdd]
      have hval : ((2 : ZMod 4).val : ℕ) = 2 := rfl
      have hpow : ((2 : ℕ) : ZMod 3) ^ 2 = 1 := by decide
      rw [hval, hpow, one_mul]
    have hQ'_cent : Q' ≤ centralizerInQ φ := Subgroup.zpowers_le.mpr hq₂_cent
    refine ⟨Q'.map inr, ?_, ?_, (normal_map_inr_iff Q').mpr ⟨hQ'_cent, inferInstance⟩,
      Subgroup.map_mono hQ'_cent⟩
    · intro hbot
      exact hQ'_ne_bot (le_bot_iff.mp fun q hq ↦ by
        have hmem : (inr q : G) ∈ Q'.map inr := ⟨q, hq, rfl⟩
        rw [hbot, Subgroup.mem_bot] at hmem
        exact Subgroup.mem_bot.mpr (inr_injective hmem))
    · intro htop
      have hmem : (cGroupGenA 3 4 2 hr : G) ∈ Q'.map inr := by rw [htop]; trivial
      rcases hmem with ⟨q, -, hq⟩
      have h1 : (0 : ZMod 3) = 1 := by
        simpa [cGroupGenA_def] using congr_arg (Multiplicative.toAdd ∘ SemidirectProduct.left) hq
      revert h1; decide
  · have htrans : ContainsTransversal (⊤ : Subgroup (Multiplicative (ZMod 3)))
        (centralizerInN φ Q') := (containsTransversal_iff_sup_eq_top).mpr (top_sup_eq _)
    refine ⟨⊤, Q', ?_, hQ'_ne_bot, ?_,
      cor_complete_conjugates (inferInstance : Q'.Normal) normal_map_inl_top htrans, htrans⟩
    · intro hbot
      have hmem : Multiplicative.ofAdd (1 : ZMod 3) ∈ (⊤ : Subgroup (Multiplicative (ZMod 3))) :=
        trivial
      rw [hbot, Subgroup.mem_bot] at hmem
      have h1 : (1 : ZMod 3) = 0 := congr_arg Multiplicative.toAdd hmem
      revert h1; decide
    · intro htop
      have hmem : (cGroupGenX 3 4 2 hr : G) ∈ semiProdSubgroup φ ⊤ Q' := by rw [htop]; trivial
      have hr_mem : Multiplicative.ofAdd (1 : ZMod 4) ∈ Q' := by
        have h := (mem_semiProdSubgroup_iff φ (fun _ _ _ _ ↦ trivial) (cGroupGenX 3 4 2 hr)).mp hmem
        simpa [cGroupGenX_def] using h.2
      rcases Subgroup.mem_zpowers_iff.mp hr_mem with ⟨k, hk⟩
      have hadd := congr_arg Multiplicative.toAdd hk
      simp only [toAdd_zpow, q₂, toAdd_ofAdd] at hadd
      have hdiv : ∀ z : ZMod 4, ¬ (z • (2 : ZMod 4) = 1) := by decide
      exact hdiv (k : ZMod 4) (by simpa using hadd)

end NonVacuity

end Papers.arxiv_2606_08591
