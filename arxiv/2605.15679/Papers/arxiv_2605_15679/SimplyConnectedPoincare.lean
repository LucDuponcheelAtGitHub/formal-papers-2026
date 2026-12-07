module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Scomparin, "Spectral separation of
   variables from equivalent Lagrangian systems", arXiv:2605.15679 (v1),
   https://arxiv.org/abs/2605.15679v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Analysis.Calculus.DifferentialForm.LocalPotentials
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UnitInterval
import TauCeti.Topology.Homotopy.Path

/-!
# Global Primitives from Local Potentials on Simply Connected Domains

This helper module proves that a covector field admitting local `C¹` primitives
(`TauCeti.HasLocalPotentials`) on a simply connected open subset `Ω` of a real normed space admits a
global primitive on `Ω`, obtained by integrating local potential increments along paths and applying
homotopy invariance.

## Main declarations

* `exists_hasFDerivAt_of_hasLocalPotentials_of_isSimplyConnected`: on a simply connected set `Ω`,
  any covector field with `TauCeti.HasLocalPotentials Ω φ` is the Fréchet derivative of a global
  real-valued function on `Ω`.
-/

public section

namespace Papers.arxiv_2605_15679

private lemma sub_eq_of_hasFDerivAt_on_open_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {g₁ g₂ : E → ℝ} {φ : E → E →L[ℝ] ℝ}
    (hg₁ : ∀ y ∈ U, HasFDerivAt g₁ (φ y) y) (hg₂ : ∀ y ∈ U, HasFDerivAt g₂ (φ y) y)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    g₁ y - g₁ x = g₂ y - g₂ x := by
  have hdiff : DifferentiableOn ℝ (fun z ↦ g₁ z - g₂ z) U := fun z hz ↦
    ((hg₁ z hz).fun_sub (hg₂ z hz)).differentiableAt.differentiableWithinAt
  have hfderiv : ∀ z ∈ U, fderivWithin ℝ (fun w ↦ g₁ w - g₂ w) U z = 0 := fun z hz ↦ by
    rw [fderivWithin_of_isOpen hU_open hz, ((hg₁ z hz).fun_sub (hg₂ z hz)).fderiv, sub_self]
  have hconst := hU_conv.is_const_of_fderivWithin_eq_zero hdiff hfderiv hy hx
  linarith

private noncomputable def localSegInc {E : Type*} (Ω : Set E) (B : E → Set E) (g : E → E → ℝ)
    (γ : unitInterval → E) (a b : unitInterval) : ℝ := by
  classical
  exact if h : ∃ z ∈ Ω, Set.MapsTo γ (Set.Icc a b) (B z)
    then g h.choose (γ b) - g h.choose (γ a)
    else 0

private lemma localSegInc_eq_of_mapsTo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {B : E → Set E} {g : E → E → ℝ} {φ : E → E →L[ℝ] ℝ}
    (hB_open : ∀ z ∈ Ω, IsOpen (B z)) (hB_conv : ∀ z ∈ Ω, Convex ℝ (B z))
    (hg : ∀ z ∈ Ω, ∀ y ∈ B z, HasFDerivAt (g z) (φ y) y)
    {γ : unitInterval → E} {a b : unitInterval} (hab : a ≤ b)
    {z : E} (hz : z ∈ Ω) (hmaps : Set.MapsTo γ (Set.Icc a b) (B z)) :
    localSegInc Ω B g γ a b = g z (γ b) - g z (γ a) := by
  classical
  have h : ∃ z' ∈ Ω, Set.MapsTo γ (Set.Icc a b) (B z') := ⟨z, hz, hmaps⟩
  unfold localSegInc
  split_ifs
  have hz' := h.choose_spec
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  exact sub_eq_of_hasFDerivAt_on_open_convex
    ((hB_open h.choose hz'.1).inter (hB_open z hz))
    ((hB_conv h.choose hz'.1).inter (hB_conv z hz))
    (fun y hy ↦ hg h.choose hz'.1 y hy.1)
    (fun y hy ↦ hg z hz y hy.2)
    ⟨hz'.2 ha, hmaps ha⟩
    ⟨hz'.2 hb, hmaps hb⟩

private lemma localSegInc_self {E : Type*} (Ω : Set E) (B : E → Set E) (g : E → E → ℝ)
    (γ : unitInterval → E) (a : unitInterval) :
    localSegInc Ω B g γ a a = 0 := by
  classical
  unfold localSegInc
  split_ifs <;> simp

private lemma localSegInc_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {B : E → Set E} {g : E → E → ℝ} {φ : E → E →L[ℝ] ℝ}
    (hB_open : ∀ z ∈ Ω, IsOpen (B z)) (hB_conv : ∀ z ∈ Ω, Convex ℝ (B z))
    (hg : ∀ z ∈ Ω, ∀ y ∈ B z, HasFDerivAt (g z) (φ y) y)
    {γ : unitInterval → E} {a c b : unitInterval} (hac : a ≤ c) (hcb : c ≤ b)
    {z : E} (hz : z ∈ Ω) (hmaps : Set.MapsTo γ (Set.Icc a b) (B z)) :
    localSegInc Ω B g γ a c + localSegInc Ω B g γ c b = localSegInc Ω B g γ a b := by
  have hmaps1 : Set.MapsTo γ (Set.Icc a c) (B z) :=
    hmaps.mono_left (Set.Icc_subset_Icc_right hcb)
  have hmaps2 : Set.MapsTo γ (Set.Icc c b) (B z) :=
    hmaps.mono_left (Set.Icc_subset_Icc_left hac)
  rw [localSegInc_eq_of_mapsTo hB_open hB_conv hg hac hz hmaps1,
    localSegInc_eq_of_mapsTo hB_open hB_conv hg hcb hz hmaps2,
    localSegInc_eq_of_mapsTo hB_open hB_conv hg (hac.trans hcb) hz hmaps]
  ring

private lemma localSegInc_const {E : Type*} (Ω : Set E) (B : E → Set E) (g : E → E → ℝ)
    {γ : unitInterval → E} {a b : unitInterval} (hab : a ≤ b) {x : E}
    (hconst : ∀ t ∈ Set.Icc a b, γ t = x) :
    localSegInc Ω B g γ a b = 0 := by
  classical
  unfold localSegInc
  split_ifs with h
  · rw [hconst a ⟨le_rfl, hab⟩, hconst b ⟨hab, le_rfl⟩, sub_self]
  · rfl

private def chainSum (f : unitInterval → unitInterval → ℝ) : List unitInterval → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: l => f a b + chainSum f (b :: l)

private noncomputable def insertUniqueI (c : unitInterval) :
    List unitInterval → List unitInterval
  | [] => [c]
  | a :: l =>
    if c < a then c :: a :: l
    else if c = a then a :: l
    else a :: insertUniqueI c l

private lemma mem_insertUniqueI {c : unitInterval} :
    ∀ {L : List unitInterval} {x : unitInterval}, x ∈ insertUniqueI c L ↔ x = c ∨ x ∈ L := by
  intro L
  induction L with
  | nil => intro x; simp [insertUniqueI]
  | cons a l ih =>
    intro x
    dsimp only [insertUniqueI]
    split_ifs with h1 h2
    · simp
    · subst h2; simp
    · simp only [List.mem_cons, ih]
      tauto

private lemma pairwise_lt_insertUniqueI {c : unitInterval} :
    ∀ {L : List unitInterval}, L.Pairwise (· < ·) → (insertUniqueI c L).Pairwise (· < ·) := by
  intro L hpair
  induction L with
  | nil => simp [insertUniqueI]
  | cons a l ih =>
    dsimp only [insertUniqueI]
    split_ifs with h1 h2
    · refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hpair⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h1
      · exact lt_trans h1 ((List.pairwise_cons.mp hpair).1 x hx')
    · exact hpair
    · have hgt : a < c := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, ih (List.pairwise_cons.mp hpair).2⟩
      rcases mem_insertUniqueI.mp hx with rfl | hx'
      · exact hgt
      · exact (List.pairwise_cons.mp hpair).1 x hx'

private lemma isChain_and_chainSum_insertUniqueI {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set E} {B : E → Set E} {g : E → E → ℝ} {φ : E → E →L[ℝ] ℝ}
    (hB_open : ∀ z ∈ Ω, IsOpen (B z)) (hB_conv : ∀ z ∈ Ω, Convex ℝ (B z))
    (hg : ∀ z ∈ Ω, ∀ y ∈ B z, HasFDerivAt (g z) (φ y) y) (γ : unitInterval → E) :
    ∀ {L : List unitInterval} {c : unitInterval},
      L ≠ [] →
      L.Pairwise (· < ·) →
      L.IsChain (fun a b ↦ ∃ z ∈ Ω, Set.MapsTo γ (Set.Icc a b) (B z)) →
      (∀ a, L.head? = some a → a ≤ c) →
      (∀ b, L.getLast? = some b → c ≤ b) →
      (insertUniqueI c L).IsChain (fun a b ↦ ∃ z ∈ Ω, Set.MapsTo γ (Set.Icc a b) (B z)) ∧
        chainSum (localSegInc Ω B g γ) (insertUniqueI c L) =
          chainSum (localSegInc Ω B g γ) L ∧
        (insertUniqueI c L).head? = L.head? ∧
        (insertUniqueI c L).getLast? = L.getLast? := by
  intro L
  induction L with
  | nil => intro c hne; exact absurd rfl hne
  | cons a l ih =>
    intro c _ hpair hchain hhead hlast
    have hac : a ≤ c := hhead a rfl
    dsimp only [insertUniqueI]
    split_ifs with hca_lt hca
    · exact absurd hca_lt (not_lt.mpr hac)
    · exact ⟨hchain, rfl, rfl, rfl⟩
    · have hlt_a : a < c := lt_of_le_of_ne hac (Ne.symm hca)
      cases l with
      | nil =>
        exfalso
        have hcb : c ≤ a := hlast a rfl
        exact absurd (lt_of_lt_of_le hlt_a hcb) (lt_irrefl _)
      | cons b l' =>
        have hchain_cons := List.isChain_cons_cons.mp hchain
        have hpair_cons := List.pairwise_cons.mp hpair
        have hbc : c ≤ b ∨ b < c := le_or_gt c b
        rcases hbc with hle | hgt
        · by_cases hcb : c = b
          · have htail_eq : insertUniqueI c (b :: l') = b :: l' := by
              simp [insertUniqueI, hcb]
            rw [htail_eq]
            exact ⟨hchain, rfl, rfl, rfl⟩
          · have hlt_b : c < b := lt_of_le_of_ne hle hcb
            have htail_eq : insertUniqueI c (b :: l') = c :: b :: l' := by
              simp [insertUniqueI, hlt_b]
            rw [htail_eq]
            rcases hchain_cons.1 with ⟨z, hz, hmaps⟩
            have hmaps1 : Set.MapsTo γ (Set.Icc a c) (B z) :=
              hmaps.mono_left (Set.Icc_subset_Icc_right hlt_b.le)
            have hmaps2 : Set.MapsTo γ (Set.Icc c b) (B z) :=
              hmaps.mono_left (Set.Icc_subset_Icc_left hlt_a.le)
            refine ⟨?_, ?_, rfl, rfl⟩
            · exact List.isChain_cons_cons.mpr ⟨⟨z, hz, hmaps1⟩,
                List.isChain_cons_cons.mpr ⟨⟨z, hz, hmaps2⟩, hchain_cons.2⟩⟩
            · simp only [chainSum]
              rw [← add_assoc, ← localSegInc_add hB_open hB_conv hg hlt_a.le hlt_b.le hz hmaps]
        · have hih := ih (List.cons_ne_nil b l') hpair_cons.2 hchain_cons.2
            (fun x hx ↦ by cases hx; exact hgt.le)
            (fun x hx ↦ hlast x (by simpa using hx))
          have hhead_tail : (insertUniqueI c (b :: l')).head? = some b := hih.2.2.1
          have hcons_eq : ∃ l'', insertUniqueI c (b :: l') = b :: l'' := by
            cases hL : insertUniqueI c (b :: l') with
            | nil => rw [hL] at hhead_tail; cases hhead_tail
            | cons y ys =>
              rw [hL] at hhead_tail
              cases hhead_tail
              exact ⟨ys, rfl⟩
          rcases hcons_eq with ⟨l'', hl''⟩
          refine ⟨List.isChain_cons.mpr ⟨fun y hy ↦ ?_, hih.1⟩, ?_, rfl, ?_⟩
          · rw [hhead_tail] at hy; cases hy; exact hchain_cons.1
          · rw [hl'']
            simp only [chainSum]
            rw [← hl'', hih.2.1]
          · rw [hl'']
            have hlast' : (b :: l'').getLast? = (b :: l').getLast? := by
              rw [← hl'']; exact hih.2.2.2
            simpa [List.getLast?_cons_cons] using hlast'

private lemma pairwise_lt_eq_of_mem_iff :
    ∀ {L₁ L₂ : List unitInterval},
      L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) → (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂ := by
  intro L₁
  induction L₁ with
  | nil =>
    intro L₂ _ _ hmem
    cases L₂ with
    | nil => rfl
    | cons b l => exact absurd ((hmem b).mpr List.mem_cons_self) List.not_mem_nil
  | cons a l₁ ih =>
    intro L₂ hp₁ hp₂ hmem
    cases L₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) List.not_mem_nil
    | cons b l₂ =>
      have hp₁' := List.pairwise_cons.mp hp₁
      have hp₂' := List.pairwise_cons.mp hp₂
      have hab : a = b := by
        rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | ha₂
        · rfl
        · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hb₁
          · rfl
          · exfalso
            exact absurd ((hp₁'.1 b hb₁).trans (hp₂'.1 a ha₂)) (lt_irrefl a)
      subst hab
      congr 1
      refine ih hp₁'.2 hp₂'.2 fun x ↦ ?_
      constructor
      · intro hx
        have hx' := (hmem x).mp (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp hx' with rfl | hx₂
        · exact absurd (hp₁'.1 x hx) (lt_irrefl x)
        · exact hx₂
      · intro hx
        have hx' := (hmem x).mpr (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp hx' with rfl | hx₁
        · exact absurd (hp₂'.1 x hx) (lt_irrefl x)
        · exact hx₁

private lemma chainSum_foldr_insertUniqueI {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set E} {B : E → Set E} {g : E → E → ℝ} {φ : E → E →L[ℝ] ℝ}
    (hB_open : ∀ z ∈ Ω, IsOpen (B z)) (hB_conv : ∀ z ∈ Ω, Convex ℝ (B z))
    (hg : ∀ z ∈ Ω, ∀ y ∈ B z, HasFDerivAt (g z) (φ y) y) (γ : unitInterval → E) :
    ∀ {L₁ L₂ : List unitInterval},
      L₁ ≠ [] → L₁.Pairwise (· < ·) →
      L₁.IsChain (fun a b ↦ ∃ z ∈ Ω, Set.MapsTo γ (Set.Icc a b) (B z)) →
      L₁.head? = some 0 → L₁.getLast? = some 1 →
      (L₂.foldr insertUniqueI L₁) ≠ [] ∧
        (L₂.foldr insertUniqueI L₁).Pairwise (· < ·) ∧
        (L₂.foldr insertUniqueI L₁).IsChain
          (fun a b ↦ ∃ z ∈ Ω, Set.MapsTo γ (Set.Icc a b) (B z)) ∧
        (L₂.foldr insertUniqueI L₁).head? = some 0 ∧
        (L₂.foldr insertUniqueI L₁).getLast? = some 1 ∧
        chainSum (localSegInc Ω B g γ) (L₂.foldr insertUniqueI L₁) =
          chainSum (localSegInc Ω B g γ) L₁ ∧
        (∀ x, x ∈ L₂.foldr insertUniqueI L₁ ↔ x ∈ L₂ ∨ x ∈ L₁) := by
  intro L₁ L₂ hne hp₁ hc₁ hh₁ hl₁
  induction L₂ with
  | nil => exact ⟨hne, hp₁, hc₁, hh₁, hl₁, rfl, by simp⟩
  | cons c l₂ ih =>
    rcases ih with ⟨hne', hp', hc', hh', hl', hsum', hmem'⟩
    dsimp only [List.foldr]
    have hstep := isChain_and_chainSum_insertUniqueI hB_open hB_conv hg γ hne' hp' hc'
      (fun a ha ↦ by rw [hh'] at ha; cases ha; exact c.2.1)
      (fun b hb ↦ by rw [hl'] at hb; cases hb; exact c.2.2)
    have hh'' : (insertUniqueI c (l₂.foldr insertUniqueI L₁)).head? = some 0 :=
      hstep.2.2.1.trans hh'
    have hne'' : insertUniqueI c (l₂.foldr insertUniqueI L₁) ≠ [] := by
      intro hemp; rw [hemp] at hh''; cases hh''
    refine ⟨hne'', pairwise_lt_insertUniqueI hp', hstep.1, hh'', hstep.2.2.2.trans hl',
      hstep.2.1.trans hsum', fun x ↦ ?_⟩
    simp only [mem_insertUniqueI, hmem', List.mem_cons]
    tauto

private noncomputable def monoChainAux (t : ℕ → unitInterval) : ℕ → ℕ → List unitInterval
  | a, 0 => [t a]
  | a, k + 1 =>
    if t a = t (a + 1) then monoChainAux t (a + 1) k
    else t a :: monoChainAux t (a + 1) k

private lemma monoChainAux_spec (R : unitInterval → unitInterval → Prop)
    {f : unitInterval → unitInterval → ℝ} (hf_self : ∀ x, f x x = 0)
    (t : ℕ → unitInterval) (ht : Monotone t) :
    ∀ k a, (∀ i < k, R (t (a + i)) (t (a + i + 1))) →
      monoChainAux t a k ≠ [] ∧
        (monoChainAux t a k).head? = some (t a) ∧
        (monoChainAux t a k).getLast? = some (t (a + k)) ∧
        (monoChainAux t a k).Pairwise (· < ·) ∧
        (monoChainAux t a k).IsChain R ∧
        chainSum f (monoChainAux t a k) = ∑ i ∈ Finset.range k, f (t (a + i)) (t (a + i + 1)) ∧
        ∀ x ∈ monoChainAux t a k, t a ≤ x ∧ x ≤ t (a + k) := by
  intro k
  induction k with
  | zero =>
    intro a _
    refine ⟨List.cons_ne_nil _ _, rfl, rfl, List.pairwise_singleton _ _,
      List.isChain_singleton _, by simp; rfl, fun x hx ↦ ?_⟩
    simp only [monoChainAux, List.mem_singleton] at hx
    subst hx
    exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    intro a hR
    have hR' : ∀ i < k, R (t (a + 1 + i)) (t (a + 1 + i + 1)) := fun i hi ↦ by
      have h := hR (i + 1) (Nat.succ_lt_succ hi)
      rwa [show a + (i + 1) = a + 1 + i by omega] at h
    rcases ih (a + 1) hR' with ⟨hne, hhead, hlast, hpair, hchain, hsum, hbounds⟩
    dsimp only [monoChainAux]
    split_ifs with heq
    · have hsum_succ : ∑ i ∈ Finset.range (k + 1), f (t (a + i)) (t (a + i + 1)) =
          ∑ i ∈ Finset.range k, f (t (a + 1 + i)) (t (a + 1 + i + 1)) := by
        rw [Finset.sum_range_succ', add_zero, heq, hf_self, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show a + (i + 1) = a + 1 + i by omega]
      refine ⟨hne, by rw [hhead, heq], by rwa [show a + (k + 1) = a + 1 + k by omega],
        hpair, hchain, hsum.trans hsum_succ.symm, fun x hx ↦ ?_⟩
      have hx' := hbounds x hx
      rw [← heq, show a + 1 + k = a + (k + 1) by omega] at hx'
      exact hx'
    · have hlt : t a < t (a + 1) := lt_of_le_of_ne (ht (Nat.le_succ a)) heq
      have hcons_tail : ∃ b l, monoChainAux t (a + 1) k = b :: l := by
        cases hL : monoChainAux t (a + 1) k with
        | nil => exact absurd hL hne
        | cons b l => exact ⟨b, l, rfl⟩
      rcases hcons_tail with ⟨b, l, hbl⟩
      have hba : b = t (a + 1) := by
        rw [hbl] at hhead; cases hhead; rfl
      subst hba
      have hlast' : (t a :: monoChainAux t (a + 1) k).getLast? = some (t (a + (k + 1))) := by
        rw [hbl] at hlast ⊢
        simpa [List.getLast?_cons_cons, show a + 1 + k = a + (k + 1) by omega] using hlast
      have hpair' : (t a :: monoChainAux t (a + 1) k).Pairwise (· < ·) :=
        List.pairwise_cons.mpr ⟨fun x hx ↦ lt_of_lt_of_le hlt (hbounds x hx).1, hpair⟩
      have hchain' : (t a :: monoChainAux t (a + 1) k).IsChain R := by
        rw [hbl] at hchain ⊢
        exact List.isChain_cons_cons.mpr ⟨hR 0 (Nat.zero_lt_succ k), hchain⟩
      have hsum' : chainSum f (t a :: monoChainAux t (a + 1) k) =
          ∑ i ∈ Finset.range (k + 1), f (t (a + i)) (t (a + i + 1)) := by
        rw [hbl] at hsum ⊢
        simp only [chainSum]
        rw [hsum, Finset.sum_range_succ', add_zero, add_comm (f (t a) (t (a + 1)))]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show a + (i + 1) = a + 1 + i by omega]
      refine ⟨List.cons_ne_nil _ _, rfl, hlast', hpair', hchain', hsum', fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨le_rfl, ht (Nat.le_add_right a (k + 1))⟩
      · have hx'' := hbounds x hx'
        refine ⟨hlt.le.trans hx''.1, ?_⟩
        rw [show a + (k + 1) = a + 1 + k by omega]
        exact hx''.2

private noncomputable def pathInt {E : Type*} (Ω : Set E) (B : E → Set E) (g : E → E → ℝ)
    (γ : unitInterval → E) : ℝ := by
  classical
  exact if h : ∃ (t : ℕ → unitInterval) (N : ℕ),
      t 0 = 0 ∧ Monotone t ∧ t N = 1 ∧
        ∀ k < N, ∃ z ∈ Ω, Set.MapsTo γ (Set.Icc (t k) (t (k + 1))) (B z)
    then ∑ k ∈ Finset.range h.choose_spec.choose,
      localSegInc Ω B g γ (h.choose k) (h.choose (k + 1))
    else 0

private lemma pathInt_eq_sum_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {B : E → Set E} {g : E → E → ℝ} {φ : E → E →L[ℝ] ℝ}
    (hB_open : ∀ z ∈ Ω, IsOpen (B z)) (hB_conv : ∀ z ∈ Ω, Convex ℝ (B z))
    (hg : ∀ z ∈ Ω, ∀ y ∈ B z, HasFDerivAt (g z) (φ y) y)
    {γ : unitInterval → E} {t : ℕ → unitInterval} {N : ℕ}
    (ht0 : t 0 = 0) (ht_mono : Monotone t) (htN : t N = 1)
    (hcov : ∀ k < N, ∃ z ∈ Ω, Set.MapsTo γ (Set.Icc (t k) (t (k + 1))) (B z)) :
    pathInt Ω B g γ = ∑ k ∈ Finset.range N, localSegInc Ω B g γ (t k) (t (k + 1)) := by
  classical
  have h : ∃ (t : ℕ → unitInterval) (N : ℕ),
      t 0 = 0 ∧ Monotone t ∧ t N = 1 ∧
        ∀ k < N, ∃ z ∈ Ω, Set.MapsTo γ (Set.Icc (t k) (t (k + 1))) (B z) :=
    ⟨t, N, ht0, ht_mono, htN, hcov⟩
  unfold pathInt
  split_ifs
  set t₀ := h.choose
  set N₀ := h.choose_spec.choose
  have ht₀ : t₀ 0 = 0 ∧ Monotone t₀ ∧ t₀ N₀ = 1 ∧
      ∀ k < N₀, ∃ z ∈ Ω, Set.MapsTo γ (Set.Icc (t₀ k) (t₀ (k + 1))) (B z) :=
    h.choose_spec.choose_spec
  let L₁ := monoChainAux t₀ 0 N₀
  let L₂ := monoChainAux t 0 N
  let R : unitInterval → unitInterval → Prop :=
    fun a b ↦ ∃ z ∈ Ω, Set.MapsTo γ (Set.Icc a b) (B z)
  have hs₁ := monoChainAux_spec R (localSegInc_self Ω B g γ) t₀ ht₀.2.1 N₀ 0
    (fun i hi ↦ by simpa [R] using ht₀.2.2.2 i hi)
  have hs₂ := monoChainAux_spec R (localSegInc_self Ω B g γ) t ht_mono N 0
    (fun i hi ↦ by simpa [R] using hcov i hi)
  rw [ht₀.1] at hs₁
  rw [show t₀ (0 + N₀) = 1 from by simpa using ht₀.2.2.1] at hs₁
  rw [ht0] at hs₂
  rw [show t (0 + N) = 1 from by simpa using htN] at hs₂
  simp only [zero_add] at hs₁ hs₂
  have hf₁ := chainSum_foldr_insertUniqueI hB_open hB_conv hg γ
    (L₁ := L₁) (L₂ := L₂) hs₁.1 hs₁.2.2.2.1 hs₁.2.2.2.2.1 hs₁.2.1 hs₁.2.2.1
  have hf₂ := chainSum_foldr_insertUniqueI hB_open hB_conv hg γ
    (L₁ := L₂) (L₂ := L₁) hs₂.1 hs₂.2.2.2.1 hs₂.2.2.2.2.1 hs₂.2.1 hs₂.2.2.1
  have heqL : L₂.foldr insertUniqueI L₁ = L₁.foldr insertUniqueI L₂ :=
    pairwise_lt_eq_of_mem_iff hf₁.2.1 hf₂.2.1 fun x ↦ by
      rw [hf₁.2.2.2.2.2.2, hf₂.2.2.2.2.2.2, or_comm]
  have hchainEq : chainSum (localSegInc Ω B g γ) L₁ = chainSum (localSegInc Ω B g γ) L₂ := by
    rw [← hf₁.2.2.2.2.2.1, heqL, hf₂.2.2.2.2.2.1]
  rw [← hs₁.2.2.2.2.2.1, ← hs₂.2.2.2.2.2.1]
  exact hchainEq

private lemma exists_validPartition_of_continuous {E : Type*} [TopologicalSpace E]
    {Ω : Set E} {B : E → Set E}
    (hB_open : ∀ z ∈ Ω, IsOpen (B z)) (hB_mem : ∀ z ∈ Ω, z ∈ B z)
    {γ : unitInterval → E} (hγ_cont : Continuous γ) (hγ_mem : ∀ s, γ s ∈ Ω) :
    ∃ (t : ℕ → unitInterval) (N : ℕ),
      t 0 = 0 ∧ Monotone t ∧ t N = 1 ∧
        ∀ k < N, ∃ z ∈ Ω, Set.MapsTo γ (Set.Icc (t k) (t (k + 1))) (B z) := by
  let c : Ω → Set unitInterval := fun z ↦ γ ⁻¹' B z.1
  have hc_open : ∀ z : Ω, IsOpen (c z) := fun z ↦
    (hB_open z.1 z.2).preimage hγ_cont
  have hc_cov : Set.univ ⊆ ⋃ z : Ω, c z := fun s _ ↦
    Set.mem_iUnion.mpr ⟨⟨γ s, hγ_mem s⟩, hB_mem (γ s) (hγ_mem s)⟩
  rcases exists_monotone_Icc_subset_open_cover_unitInterval hc_open hc_cov with
    ⟨t, ht0, ht_mono, ⟨N, hN⟩, hcov⟩
  refine ⟨t, N, ht0, ht_mono, hN N le_rfl, fun k _ ↦ ?_⟩
  rcases hcov k with ⟨⟨z, hz⟩, hsub⟩
  exact ⟨z, hz, fun s hs ↦ hsub hs⟩

private lemma pathInt_eq_of_homotopy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {B : E → Set E} {g : E → E → ℝ} {φ : E → E →L[ℝ] ℝ}
    (hB_open : ∀ z ∈ Ω, IsOpen (B z)) (hB_conv : ∀ z ∈ Ω, Convex ℝ (B z))
    (hB_mem : ∀ z ∈ Ω, z ∈ B z) (hg : ∀ z ∈ Ω, ∀ y ∈ B z, HasFDerivAt (g z) (φ y) y)
    {a b : E} {p q : Path a b} (K : p.Homotopy q) (hK : ∀ t x, K (t, x) ∈ Ω) :
    pathInt Ω B g p = pathInt Ω B g q := by
  let c : Ω → Set (unitInterval × unitInterval) := fun z ↦ K ⁻¹' B z.1
  have hc_open : ∀ z : Ω, IsOpen (c z) := fun z ↦
    (hB_open z.1 z.2).preimage K.continuous
  have hc_cov : Set.univ ⊆ ⋃ z : Ω, c z := fun tx _ ↦
    Set.mem_iUnion.mpr ⟨⟨K tx, hK tx.1 tx.2⟩, hB_mem (K tx) (hK tx.1 tx.2)⟩
  rcases exists_monotone_Icc_subset_open_cover_unitInterval_prod_self hc_open hc_cov with
    ⟨t, ht0, ht_mono, ⟨N, hN⟩, hcov⟩
  have htN : t N = 1 := hN N le_rfl
  let row : ℕ → unitInterval → E := fun i x ↦ K (t i, x)
  have hrow_cov : ∀ i j : ℕ, ∃ z ∈ Ω,
      Set.MapsTo (row i) (Set.Icc (t j) (t (j + 1))) (B z) := fun i j ↦ by
    rcases hcov i j with ⟨⟨z, hz⟩, hsub⟩
    exact ⟨z, hz, fun x hx ↦ hsub ⟨⟨le_rfl, ht_mono (Nat.le_succ i)⟩, hx⟩⟩
  have hrow_eq : ∀ i, pathInt Ω B g (row i) = pathInt Ω B g (row (i + 1)) := fun i ↦ by
    rw [pathInt_eq_sum_range hB_open hB_conv hg ht0 ht_mono htN (fun j _ ↦ hrow_cov i j),
      pathInt_eq_sum_range hB_open hB_conv hg ht0 ht_mono htN (fun j _ ↦ hrow_cov (i + 1) j)]
    have hdiff_zero : (∑ j ∈ Finset.range N, localSegInc Ω B g (row i) (t j) (t (j + 1))) -
        (∑ j ∈ Finset.range N, localSegInc Ω B g (row (i + 1)) (t j) (t (j + 1))) = 0 := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j : ℕ,
          localSegInc Ω B g (row i) (t j) (t (j + 1)) -
            localSegInc Ω B g (row (i + 1)) (t j) (t (j + 1)) =
          localSegInc Ω B g (fun s ↦ K (s, t j)) (t i) (t (i + 1)) -
            localSegInc Ω B g (fun s ↦ K (s, t (j + 1))) (t i) (t (i + 1)) := fun j ↦ by
        rcases hcov i j with ⟨⟨z, hz⟩, hsub⟩
        have hti : t i ≤ t (i + 1) := ht_mono (Nat.le_succ i)
        have htj : t j ≤ t (j + 1) := ht_mono (Nat.le_succ j)
        have hm1 : Set.MapsTo (row i) (Set.Icc (t j) (t (j + 1))) (B z) :=
          fun x hx ↦ hsub ⟨⟨le_rfl, hti⟩, hx⟩
        have hm2 : Set.MapsTo (row (i + 1)) (Set.Icc (t j) (t (j + 1))) (B z) :=
          fun x hx ↦ hsub ⟨⟨hti, le_rfl⟩, hx⟩
        have hm3 : Set.MapsTo (fun s ↦ K (s, t j)) (Set.Icc (t i) (t (i + 1))) (B z) :=
          fun s hs ↦ hsub ⟨hs, ⟨le_rfl, htj⟩⟩
        have hm4 : Set.MapsTo (fun s ↦ K (s, t (j + 1))) (Set.Icc (t i) (t (i + 1))) (B z) :=
          fun s hs ↦ hsub ⟨hs, ⟨htj, le_rfl⟩⟩
        rw [localSegInc_eq_of_mapsTo hB_open hB_conv hg htj hz hm1,
          localSegInc_eq_of_mapsTo hB_open hB_conv hg htj hz hm2,
          localSegInc_eq_of_mapsTo hB_open hB_conv hg hti hz hm3,
          localSegInc_eq_of_mapsTo hB_open hB_conv hg hti hz hm4]
        dsimp [row]
        ring
      simp_rw [hterm]
      rw [Finset.sum_range_sub'
        (fun j ↦ localSegInc Ω B g (fun s ↦ K (s, t j)) (t i) (t (i + 1))) N]
      have hleft : localSegInc Ω B g (fun s ↦ K (s, t 0)) (t i) (t (i + 1)) = 0 :=
        localSegInc_const Ω B g (ht_mono (Nat.le_succ i)) (x := a) fun s _ ↦ by
          rw [ht0]; simp
      have hright : localSegInc Ω B g (fun s ↦ K (s, t N)) (t i) (t (i + 1)) = 0 :=
        localSegInc_const Ω B g (ht_mono (Nat.le_succ i)) (x := b) fun s _ ↦ by
          rw [htN]; simp
      rw [hleft, hright, sub_zero]
    exact sub_eq_zero.mp hdiff_zero
  have hrow_N : ∀ k, pathInt Ω B g (row 0) = pathInt Ω B g (row k) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact ih.trans (hrow_eq k)
  have hp_eq : (p : unitInterval → E) = row 0 := by
    funext x; simp [row, ht0]
  have hq_eq : (q : unitInterval → E) = row N := by
    funext x; simp [row, htN]
  rw [hp_eq, hq_eq]
  exact hrow_N N

private lemma pathInt_trans {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {B : E → Set E} {g : E → E → ℝ} {φ : E → E →L[ℝ] ℝ}
    (hB_open : ∀ z ∈ Ω, IsOpen (B z)) (hB_conv : ∀ z ∈ Ω, Convex ℝ (B z))
    (hB_mem : ∀ z ∈ Ω, z ∈ B z) (hg : ∀ z ∈ Ω, ∀ y ∈ B z, HasFDerivAt (g z) (φ y) y)
    {a b c : E} {γ₁ : Path a b} {γ₂ : Path b c}
    (hγ₁ : ∀ s, γ₁ s ∈ Ω) (hγ₂ : ∀ s, γ₂ s ∈ Ω) :
    pathInt Ω B g (γ₁.trans γ₂) = pathInt Ω B g γ₁ + pathInt Ω B g γ₂ := by
  rcases exists_validPartition_of_continuous hB_open hB_mem γ₁.continuous hγ₁ with
    ⟨t₁, N₁, ht₁0, ht₁_mono, ht₁N, hcov₁⟩
  rcases exists_validPartition_of_continuous hB_open hB_mem γ₂.continuous hγ₂ with
    ⟨t₂, N₂, ht₂0, ht₂_mono, ht₂N, hcov₂⟩
  have hN₁ : 1 ≤ N₁ := by
    by_contra h
    have h0 : N₁ = 0 := by omega
    subst h0
    have : (0 : ℝ) = 1 := congrArg Subtype.val (ht₁0.symm.trans ht₁N)
    norm_num at this
  have hN₂ : 1 ≤ N₂ := by
    by_contra h
    have h0 : N₂ = 0 := by omega
    subst h0
    have : (0 : ℝ) = 1 := congrArg Subtype.val (ht₂0.symm.trans ht₂N)
    norm_num at this
  let t : ℕ → unitInterval := fun k ↦
    if k < N₁ then
      ⟨(t₁ k : ℝ) / 2, by constructor <;> linarith [(t₁ k).2.1, (t₁ k).2.2]⟩
    else
      ⟨(1 + (t₂ (k - N₁) : ℝ)) / 2,
        by constructor <;> linarith [(t₂ (k - N₁)).2.1, (t₂ (k - N₁)).2.2]⟩
  have ht0 : t 0 = 0 := by
    dsimp [t]; split_ifs with h
    · ext; simp [ht₁0]
    · omega
  have htN : t (N₁ + N₂) = 1 := by
    dsimp [t]; split_ifs with h
    · omega
    · ext; simp [ht₂N]
  have ht_mono_step : ∀ k, t k ≤ t (k + 1) := fun k ↦ by
    dsimp [t]
    split_ifs with hk hk1 hk1
    · change (t₁ k : ℝ) / 2 ≤ (t₁ (k + 1) : ℝ) / 2
      linarith [show (t₁ k : ℝ) ≤ t₁ (k + 1) from ht₁_mono (Nat.le_succ k)]
    · have hkeq : k + 1 - N₁ = 0 := by omega
      rw [hkeq, ht₂0]
      change (t₁ k : ℝ) / 2 ≤ (1 + (0 : ℝ)) / 2
      linarith [(t₁ k).2.2]
    · omega
    · change (1 + (t₂ (k - N₁) : ℝ)) / 2 ≤ (1 + (t₂ (k + 1 - N₁) : ℝ)) / 2
      have hle : k - N₁ ≤ k + 1 - N₁ := by omega
      linarith [show (t₂ (k - N₁) : ℝ) ≤ t₂ (k + 1 - N₁) from ht₂_mono hle]
  have ht_mono : Monotone t := monotone_nat_of_le_succ ht_mono_step
  have ht_le : ∀ k ≤ N₁, (t k : ℝ) = (t₁ k : ℝ) / 2 := fun k hk ↦ by
    rcases lt_or_eq_of_le hk with hlt | rfl
    · simp [t, hlt]
    · simp [t, ht₂0, ht₁N]
  have ht_ge : ∀ j, (t (N₁ + j) : ℝ) = (1 + (t₂ j : ℝ)) / 2 := fun j ↦ by
    simp [t]
  have hcov_left : ∀ k < N₁, ∀ {z : E}, z ∈ Ω →
      Set.MapsTo γ₁ (Set.Icc (t₁ k) (t₁ (k + 1))) (B z) →
      Set.MapsTo (γ₁.trans γ₂) (Set.Icc (t k) (t (k + 1))) (B z) := fun k hk z _ hmaps u hu ↦ by
    have hu1 : (t₁ k : ℝ) ≤ 2 * (u : ℝ) := by
      have h1 : (t k : ℝ) ≤ u := hu.1
      rw [ht_le k hk.le] at h1
      linarith
    have hu2 : 2 * (u : ℝ) ≤ t₁ (k + 1) := by
      have h2 : (u : ℝ) ≤ t (k + 1) := hu.2
      rw [ht_le (k + 1) hk] at h2
      linarith
    let v : unitInterval :=
      ⟨2 * (u : ℝ), by constructor <;> linarith [(t₁ k).2.1, (t₁ (k + 1)).2.2]⟩
    have hv : (v : ℝ) = 2 * (u : ℝ) := rfl
    rw [Path.trans_apply_of_eq_two_mul γ₁ γ₂ v hv]
    exact hmaps ⟨hu1, hu2⟩
  have hcov_right : ∀ j < N₂, ∀ {z : E}, z ∈ Ω →
      Set.MapsTo γ₂ (Set.Icc (t₂ j) (t₂ (j + 1))) (B z) →
      Set.MapsTo (γ₁.trans γ₂) (Set.Icc (t (N₁ + j)) (t (N₁ + (j + 1)))) (B z) :=
      fun j hj z _ hmaps u hu ↦ by
    have hu1 : (t₂ j : ℝ) ≤ 2 * (u : ℝ) - 1 := by
      have h1 : (t (N₁ + j) : ℝ) ≤ u := hu.1
      rw [ht_ge j] at h1
      linarith
    have hu2 : 2 * (u : ℝ) - 1 ≤ t₂ (j + 1) := by
      have h2 : (u : ℝ) ≤ t (N₁ + (j + 1)) := hu.2
      rw [ht_ge (j + 1)] at h2
      linarith
    let v : unitInterval :=
      ⟨2 * (u : ℝ) - 1, by constructor <;> linarith [(t₂ j).2.1, (t₂ (j + 1)).2.2]⟩
    have hv : (v : ℝ) = 2 * (u : ℝ) - 1 := rfl
    rw [Path.trans_apply_of_eq_two_mul_sub_one γ₁ γ₂ v hv]
    exact hmaps ⟨hu1, hu2⟩
  have hcov : ∀ k < N₁ + N₂, ∃ z ∈ Ω,
      Set.MapsTo (γ₁.trans γ₂) (Set.Icc (t k) (t (k + 1))) (B z) := fun k hk ↦ by
    by_cases hk1 : k < N₁
    · rcases hcov₁ k hk1 with ⟨z, hz, hm⟩
      exact ⟨z, hz, hcov_left k hk1 hz hm⟩
    · have hj : k - N₁ < N₂ := by omega
      rcases hcov₂ (k - N₁) hj with ⟨z, hz, hm⟩
      refine ⟨z, hz, ?_⟩
      convert hcov_right (k - N₁) hj hz hm using 2 <;> congr 1 <;> omega
  rw [pathInt_eq_sum_range hB_open hB_conv hg ht0 ht_mono htN hcov,
    pathInt_eq_sum_range hB_open hB_conv hg ht₁0 ht₁_mono ht₁N hcov₁,
    pathInt_eq_sum_range hB_open hB_conv hg ht₂0 ht₂_mono ht₂N hcov₂,
    Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : k < N₁ := Finset.mem_range.mp hk
    rcases hcov₁ k hk1 with ⟨z, hz, hm⟩
    have hm' := hcov_left k hk1 hz hm
    rw [localSegInc_eq_of_mapsTo hB_open hB_conv hg (ht_mono (Nat.le_succ k)) hz hm',
      localSegInc_eq_of_mapsTo hB_open hB_conv hg (ht₁_mono (Nat.le_succ k)) hz hm]
    have hpt0 : (γ₁.trans γ₂) (t k) = γ₁ (t₁ k) :=
      Path.trans_apply_of_eq_two_mul γ₁ γ₂ (t₁ k) (by rw [ht_le k hk1.le]; ring)
    have hpt1 : (γ₁.trans γ₂) (t (k + 1)) = γ₁ (t₁ (k + 1)) :=
      Path.trans_apply_of_eq_two_mul γ₁ γ₂ (t₁ (k + 1)) (by rw [ht_le (k + 1) hk1]; ring)
    rw [hpt0, hpt1]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : j < N₂ := Finset.mem_range.mp hj
    rcases hcov₂ j hj1 with ⟨z, hz, hm⟩
    have hm' := hcov_right j hj1 hz hm
    have hm'' : Set.MapsTo (γ₁.trans γ₂) (Set.Icc (t (N₁ + j)) (t (N₁ + j + 1))) (B z) := by
      simpa [Nat.add_assoc] using hm'
    rw [localSegInc_eq_of_mapsTo hB_open hB_conv hg (ht_mono (Nat.le_succ (N₁ + j))) hz hm'',
      localSegInc_eq_of_mapsTo hB_open hB_conv hg (ht₂_mono (Nat.le_succ j)) hz hm]
    have hpt0 : (γ₁.trans γ₂) (t (N₁ + j)) = γ₂ (t₂ j) :=
      Path.trans_apply_of_eq_two_mul_sub_one γ₁ γ₂ (t₂ j) (by rw [ht_ge j]; ring)
    have hpt1 : (γ₁.trans γ₂) (t (N₁ + j + 1)) = γ₂ (t₂ (j + 1)) := by
      rw [show N₁ + j + 1 = N₁ + (j + 1) by omega]
      exact Path.trans_apply_of_eq_two_mul_sub_one γ₁ γ₂ (t₂ (j + 1)) (by rw [ht_ge (j + 1)]; ring)
    rw [hpt0, hpt1]

/-- Any covector field with local potentials on a simply connected domain is globally exact on that
domain. -/
theorem exists_hasFDerivAt_of_hasLocalPotentials_of_isSimplyConnected
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩsc : IsSimplyConnected Ω) {φ : E → E →L[ℝ] ℝ}
    (hloc : TauCeti.HasLocalPotentials Ω φ) :
    ∃ f : E → ℝ, ∀ q ∈ Ω, HasFDerivAt f (φ q) q := by
  classical
  have hB_ex : ∀ z ∈ Ω, ∃ r > 0, Metric.ball z r ⊆ Ω ∧ ∃ g : E → ℝ,
      ∀ y ∈ Metric.ball z r, HasFDerivAt g (φ y) y := fun z hz ↦ by
    rcases TauCeti.hasLocalPotentials_iff.mp hloc z hz with ⟨r, hr, hsub, g, _, hdg⟩
    exact ⟨r, hr, hsub, g, hdg⟩
  let rad : E → ℝ := fun z ↦ if hz : z ∈ Ω then (hB_ex z hz).choose else 1
  let B : E → Set E := fun z ↦ Metric.ball z (rad z)
  let g : E → E → ℝ := fun z ↦
    if hz : z ∈ Ω then (hB_ex z hz).choose_spec.2.2.choose else fun _ ↦ 0
  have hrad_pos : ∀ z ∈ Ω, 0 < rad z := fun z hz ↦ by
    dsimp [rad]; split_ifs; exact (hB_ex z hz).choose_spec.1
  have hB_sub : ∀ z ∈ Ω, B z ⊆ Ω := fun z hz ↦ by
    dsimp [B, rad]; split_ifs; exact (hB_ex z hz).choose_spec.2.1
  have hB_open : ∀ z ∈ Ω, IsOpen (B z) := fun z _ ↦ Metric.isOpen_ball
  have hB_conv : ∀ z ∈ Ω, Convex ℝ (B z) := fun z _ ↦ convex_ball z (rad z)
  have hB_mem : ∀ z ∈ Ω, z ∈ B z := fun z hz ↦ Metric.mem_ball_self (hrad_pos z hz)
  have hg : ∀ z ∈ Ω, ∀ y ∈ B z, HasFDerivAt (g z) (φ y) y := fun z hz y hy ↦ by
    dsimp [g, B, rad] at hy ⊢
    split_ifs at hy ⊢
    exact (hB_ex z hz).choose_spec.2.2.choose_spec y hy
  rcases hΩsc.nonempty with ⟨q₀, hq₀⟩
  have hpc : IsPathConnected Ω := hΩsc.isPathConnected
  let γ : ∀ q ∈ Ω, Path q₀ q := fun q hq ↦ (hpc.joinedIn q₀ hq₀ q hq).somePath
  have hγ_mem : ∀ q (hq : q ∈ Ω) s, γ q hq s ∈ Ω := fun q hq s ↦
    (hpc.joinedIn q₀ hq₀ q hq).somePath_mem s
  let f : E → ℝ := fun q ↦ if hq : q ∈ Ω then pathInt Ω B g (γ q hq) else 0
  refine ⟨f, fun q hq ↦ ?_⟩
  have hlocal : ∀ y ∈ B q, f y = f q + (g q y - g q q) := fun y hy ↦ by
    have hyΩ : y ∈ Ω := hB_sub q hq hy
    have hseg_mem : ∀ s : unitInterval, (1 - (s : ℝ)) • q + (s : ℝ) • y ∈ B q := fun s ↦
      (hB_conv q hq) (hB_mem q hq) hy (sub_nonneg.mpr s.2.2) s.2.1 (by ring)
    let σ : Path q y :=
      { toFun := fun s ↦ (1 - (s : ℝ)) • q + (s : ℝ) • y
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    have hσ_mem : ∀ s, σ s ∈ Ω := fun s ↦ hB_sub q hq (hseg_mem s)
    have htrans_mem : ∀ s, ((γ q hq).trans σ) s ∈ Ω := fun s ↦ by
      rw [Path.trans_apply]
      split_ifs
      · exact hγ_mem q hq _
      · exact hσ_mem _
    rcases Path.exists_homotopy_forall_mem_of_isSimplyConnected hΩsc
        (hγ_mem y hyΩ) htrans_mem with ⟨K, hK⟩
    have hhom := pathInt_eq_of_homotopy hB_open hB_conv hB_mem hg K hK
    have htrans := pathInt_trans hB_open hB_conv hB_mem hg (hγ_mem q hq) hσ_mem
    have hσ_int : pathInt Ω B g σ = g q y - g q q := by
      let t : ℕ → unitInterval := fun k ↦ if k = 0 then 0 else 1
      have ht0 : t 0 = 0 := rfl
      have ht1 : t 1 = 1 := rfl
      have ht_mono : Monotone t := monotone_nat_of_le_succ fun k ↦ by
        dsimp [t]; split_ifs <;> simp
      have hcovσ : ∀ k < 1, ∃ z ∈ Ω, Set.MapsTo σ (Set.Icc (t k) (t (k + 1))) (B z) :=
        fun k hk ↦ ⟨q, hq, fun s _ ↦ hseg_mem s⟩
      rw [pathInt_eq_sum_range hB_open hB_conv hg ht0 ht_mono ht1 hcovσ, Finset.sum_range_one]
      have hmσ : Set.MapsTo σ (Set.Icc (t 0) (t (0 + 1))) (B q) := fun s _ ↦ hseg_mem s
      rw [localSegInc_eq_of_mapsTo hB_open hB_conv hg (ht_mono (Nat.le_succ 0)) hq hmσ,
        ht0, show t (0 + 1) = 1 from ht1, σ.source, σ.target]
    dsimp [f]
    split_ifs
    rw [hhom, htrans, hσ_int]
  have hfderiv_const : HasFDerivAt (fun y ↦ f q - g q q + g q y) (φ q) q := by
    simpa using (hasFDerivAt_const (f q - g q q) q).fun_add (hg q hq q (hB_mem q hq))
  refine hfderiv_const.congr_of_eventuallyEq ?_
  filter_upwards [(hB_open q hq).mem_nhds (hB_mem q hq)] with y hy
  rw [hlocal y hy]
  ring

end Papers.arxiv_2605_15679
