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

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2606_08591.Defs

/-!
# Normality Criteria, Conjugates, and Normalizers in Split Extensions

This module formalizes the general (not necessarily coprime or finite) results of Section 2 of
Prashun Kumar, *On the normal subgroups of a split extension* (`arXiv:2606.08591`), characterizing
when an internal semidirect-product subgroup `N' ⋊ Q'` is normal in `G = N ⋊[φ] Q`, describing the
conjugates and normalizer of `H' ◁ H` in `N ⋊[φ] H` via left coset transversals of `C_N(H')`, and
recording concrete finite-group counterexamples for the statement discrepancies documented in
`README.md#formalization-notes`.

## Main declarations

* `Papers.«arxiv-2606.08591».prop_normal_subgroups`: necessary and sufficient normality and
  commutator conditions for `N' ⋊ Q'` to be normal in `N ⋊[φ] Q`.
* `Papers.«arxiv-2606.08591».cor_normal_subgroups`: repaired equivalence characterizing normality
  of `N' ⋊ Q'` via `(N'.map inl).Normal`, `Q'.Normal`, and `[N, Q'] ≤ N'`.
* `Papers.«arxiv-2606.08591».cor_normal_subgroups_commutator`: normality of `[N, Q] ⋊ Q'` in
  `N ⋊[φ] Q` for any normal subgroup `Q' ◁ Q`.
* `Papers.«arxiv-2606.08591».prop_complete_conjugates`: complete and irredundant parametrization
  of the `G`-conjugates of `H' ◁ H` by a left transversal of `C_N(H')` in `N`, together with the
  normalizer identity `N_G(H') = C_N(H') ⋊ H`.
* `Papers.«arxiv-2606.08591».cor_complete_conjugates`: sufficient transversal condition for
  `N' ⋊ H'` to be normal in `N ⋊[φ] H`.
* `Papers.«arxiv-2606.08591».counterexample_cor_normal_subgroups_unrepaired`,
  `Papers.«arxiv-2606.08591».counterexample_split_extension_centralizer_not_normal`,
  `Papers.«arxiv-2606.08591».counterexample_complete_conjugates_right_transversal`: compiling
  finite-group counterexamples witnessing the Section 2 discrepancies recorded in
  `README.md#formalization-notes`.

## Source correspondence

* Proposition 2.1 (`On_the_normal_subgroups_of_a_split_extension.tex:189-191`) →
  `prop_normal_subgroups`
* Corollary 2.2 (`On_the_normal_subgroups_of_a_split_extension.tex:199-201`) →
  `cor_normal_subgroups`, `cor_normal_subgroups_commutator`
* Proposition 2.4 (`On_the_normal_subgroups_of_a_split_extension.tex:241-248`) →
  `prop_complete_conjugates`
* Corollary 2.5 (`On_the_normal_subgroups_of_a_split_extension.tex:259-261`) →
  `cor_complete_conjugates`

## Formalization notes

* In Corollary 2.2 (`On_the_normal_subgroups_of_a_split_extension.tex:199-201`),
  `[\hat{N}, Q] \leq \hat{N}` is a typographical slip for `[N, \hat{Q}] \leq \hat{N}`
  (`counterexample_cor_normal_subgroups_unrepaired` on `C_3 ⋊ C_2 ≅ S_3`).
* In Theorem 2.3 (`On_the_normal_subgroups_of_a_split_extension.tex:215-218`), the converse for
  case `(ii)` requires `\hat{Q} \trianglelefteq Q` in addition to `\hat{Q} \leq C_Q(N)` when
  `C_Q(N)` is non-abelian (`counterexample_split_extension_centralizer_not_normal` on `C_5 × S_3`).
* In Proposition 2.4(i) (`On_the_normal_subgroups_of_a_split_extension.tex:241-252`), under the
  conjugation convention `a ^ x = x * a * x⁻¹` and the proof's factorization `a = t * a'` with
  `a' ∈ C_N(H')`, `T` must be a left coset transversal (`Subgroup.IsComplement T (C_N(H'))`)
  rather than a right coset transversal (`counterexample_complete_conjugates_right_transversal`
  on `S_3 ⋊ C_2`).
-/

public section

namespace Papers.arxiv_2606_08591

open SemidirectProduct
open scoped commutatorElement Pointwise

section SemidirectNormalAPI

variable {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N}

/-- Explicit formula for the commutator `[inl n, inr q]` inside `N ⋊[φ] Q`. -/
theorem commutator_inl_inr (n : N) (q : Q) :
    ⁅(inl n : N ⋊[φ] Q), (inr q : N ⋊[φ] Q)⁆ = inl (n * (φ q n)⁻¹) := by
  ext <;> simp [commutatorElement_def]

/-- Characterization of normality of `N'.map inl` in `N ⋊[φ] Q` via normality in `N` and
`Q`-invariance under `φ`. -/
theorem normal_map_inl_iff (N' : Subgroup N) :
    (N'.map (inl : N →* N ⋊[φ] Q)).Normal ↔
      N'.Normal ∧ ∀ q : Q, ∀ n ∈ N', φ q n ∈ N' := by
  constructor
  · intro hG
    refine ⟨⟨fun n hn a ↦ ?_⟩, fun q n hn ↦ ?_⟩
    · rcases hG.conj_mem _ ⟨n, hn, rfl⟩ (inl a) with ⟨m, hm, heq⟩
      have hm' : m = a * n * a⁻¹ := by
        simpa [mul_assoc] using congr_arg SemidirectProduct.left heq
      rwa [hm'] at hm
    · rcases hG.conj_mem _ ⟨n, hn, rfl⟩ (inr q) with ⟨m, hm, heq⟩
      have hm' : m = φ q n := by simpa using congr_arg SemidirectProduct.left heq
      rwa [hm'] at hm
  · rintro ⟨hN', hact⟩
    refine ⟨fun x hx g ↦ ?_⟩
    rcases hx with ⟨n, hn, rfl⟩
    refine ⟨g.left * φ g.right n * g.left⁻¹, hN'.conj_mem _ (hact g.right n hn) g.left, ?_⟩
    ext <;> simp [mul_assoc]

/-- The canonical image `(⊤ : Subgroup N).map inl` of `N` is normal in `N ⋊[φ] Q`. -/
theorem normal_map_inl_top :
    ((⊤ : Subgroup N).map (inl : N →* N ⋊[φ] Q)).Normal :=
  (normal_map_inl_iff ⊤).mpr ⟨inferInstance, fun _ _ _ ↦ trivial⟩

/-- Characterization of normality of `N'.map inl` in `N ⋊[φ] Q` via normality in `N` and the
commutator inclusion `[N', Q] ≤ N'`. -/
theorem normal_map_inl_iff_comm (N' : Subgroup N) :
    (N'.map (inl : N →* N ⋊[φ] Q)).Normal ↔
      N'.Normal ∧
      ⁅N'.map (inl : N →* N ⋊[φ] Q), (⊤ : Subgroup Q).map (inr : Q →* N ⋊[φ] Q)⁆ ≤
        N'.map (inl : N →* N ⋊[φ] Q) := by
  rw [normal_map_inl_iff]
  refine and_congr_right fun _ ↦ ⟨fun hact ↦ ?_, fun hcomm q n hn ↦ ?_⟩
  · rw [Subgroup.commutator_le]
    rintro _ ⟨n, hn, rfl⟩ _ ⟨q, -, rfl⟩
    rw [commutator_inl_inr]
    exact ⟨n * (φ q n)⁻¹, N'.mul_mem hn (N'.inv_mem (hact q n hn)), rfl⟩
  · have hm := Subgroup.commutator_le.mp hcomm _ ⟨n, hn, rfl⟩ _ ⟨q, trivial, rfl⟩
    rw [commutator_inl_inr] at hm
    rcases hm with ⟨m, hm, heq⟩
    have hm' : m = n * (φ q n)⁻¹ := inl_injective heq
    rw [hm'] at hm
    simpa using N'.inv_mem (N'.mul_mem (N'.inv_mem hn) hm)

/-- Characterization of normality of `Q'.map inr` in `N ⋊[φ] Q`: a subgroup of `Q` embeds as a
normal subgroup of `N ⋊[φ] Q` if and only if it is contained in `C_Q(N)` and normal in `Q`. -/
theorem normal_map_inr_iff (Q' : Subgroup Q) :
    (Q'.map (inr : Q →* N ⋊[φ] Q)).Normal ↔ Q' ≤ centralizerInQ φ ∧ Q'.Normal := by
  constructor
  · intro hG
    refine ⟨fun q hq ↦ ?_, ⟨fun q hq y ↦ ?_⟩⟩
    · rw [mem_centralizerInQ]
      ext n
      rcases hG.conj_mem _ ⟨q, hq, rfl⟩ (inl n) with ⟨q', -, heq⟩
      have hl : n * (φ q n)⁻¹ = 1 := by
        simpa using (congr_arg SemidirectProduct.left heq).symm
      exact (mul_inv_eq_one.mp hl).symm
    · rcases hG.conj_mem _ ⟨q, hq, rfl⟩ (inr y) with ⟨q', hq', heq⟩
      have hr : q' = y * q * y⁻¹ := by
        simpa [mul_assoc] using congr_arg SemidirectProduct.right heq
      rwa [← hr]
  · rintro ⟨hc, hQ'⟩
    refine ⟨fun x hx g ↦ ?_⟩
    rcases hx with ⟨q, hq, rfl⟩
    have hq_conj : g.right * q * g.right⁻¹ ∈ Q' := hQ'.conj_mem q hq g.right
    have htriv : φ (g.right * q * g.right⁻¹) = 1 := (mem_centralizerInQ φ).mp (hc hq_conj)
    refine ⟨g.right * q * g.right⁻¹, hq_conj, ?_⟩
    ext
    · have hcalc : (g * inr q * g⁻¹).left =
          g.left * φ (g.right * q * g.right⁻¹) g.left⁻¹ := by
        simp [mul_left, inv_left, map_mul, mul_assoc]
      rw [hcalc, htriv]
      simp
    · simp [mul_assoc]

/-- Necessary and sufficient conditions for an internal semidirect-product subgroup `N' ⋊ Q'` to be
normal in `N ⋊[φ] Q` in terms of `N' ◁ N`, `Q' ◁ Q`, `[N, Q'] ≤ N'`, and `[N', Q] ≤ N'`. -/
theorem prop_normal_subgroups {N' : Subgroup N} {Q' : Subgroup Q}
    (hact : ∀ q ∈ Q', ∀ n ∈ N', φ q n ∈ N') :
    (semiProdSubgroup φ N' Q').Normal ↔
      N'.Normal ∧ Q'.Normal ∧
      ⁅(⊤ : Subgroup N).map (inl : N →* N ⋊[φ] Q), Q'.map (inr : Q →* N ⋊[φ] Q)⁆ ≤
        N'.map (inl : N →* N ⋊[φ] Q) ∧
      ⁅N'.map (inl : N →* N ⋊[φ] Q), (⊤ : Subgroup Q).map (inr : Q →* N ⋊[φ] Q)⁆ ≤
        N'.map (inl : N →* N ⋊[φ] Q) := by
  have hmem := mem_semiProdSubgroup_iff φ hact
  constructor
  · intro hS
    refine ⟨⟨fun n hn a ↦ ?_⟩, ⟨fun q hq y ↦ ?_⟩, ?_, ?_⟩
    · have hc := hS.conj_mem _ (inl_mem_semiProdSubgroup φ hn) (inl a)
      simpa using ((hmem _).mp hc).1
    · have hc := hS.conj_mem _ (inr_mem_semiProdSubgroup φ hq) (inr y)
      simpa using ((hmem _).mp hc).2
    · rw [Subgroup.commutator_le]
      rintro _ ⟨a, -, rfl⟩ _ ⟨q, hq, rfl⟩
      have hc := hS.conj_mem _ (inr_mem_semiProdSubgroup φ hq) (inl a)
      have hl : a * (φ q a)⁻¹ ∈ N' := by simpa using ((hmem _).mp hc).1
      rw [commutator_inl_inr]
      exact ⟨a * (φ q a)⁻¹, hl, rfl⟩
    · rw [Subgroup.commutator_le]
      rintro _ ⟨n, hn, rfl⟩ _ ⟨y, -, rfl⟩
      have hc := hS.conj_mem _ (inl_mem_semiProdSubgroup φ hn) (inr y)
      have hl : φ y n ∈ N' := by simpa using ((hmem _).mp hc).1
      rw [commutator_inl_inr]
      exact ⟨n * (φ y n)⁻¹, N'.mul_mem hn (N'.inv_mem hl), rfl⟩
  · rintro ⟨hN', hQ', hNQ', hN'Q⟩
    have hN'_G : (N'.map (inl : N →* N ⋊[φ] Q)).Normal :=
      (normal_map_inl_iff_comm N').mpr ⟨hN', hN'Q⟩
    refine ⟨fun s hs g ↦ ?_⟩
    rw [← inl_left_mul_inr_right s, ← inl_left_mul_inr_right g]
    obtain ⟨hsL, hsR⟩ := (hmem s).mp hs
    have hconjR : (inl g.left * inr g.right : N ⋊[φ] Q) * inr s.right *
        (inl g.left * inr g.right)⁻¹ =
        ⁅(inl g.left : N ⋊[φ] Q), (inr (g.right * s.right * g.right⁻¹) : N ⋊[φ] Q)⁆ *
          inr (g.right * s.right * g.right⁻¹) := by
      ext <;> simp [commutatorElement_def, mul_assoc]
    have hq_mem : g.right * s.right * g.right⁻¹ ∈ Q' := hQ'.conj_mem _ hsR g.right
    have hcomm_mem : ⁅(inl g.left : N ⋊[φ] Q), (inr (g.right * s.right * g.right⁻¹) : N ⋊[φ] Q)⁆ ∈
        N'.map (inl : N →* N ⋊[φ] Q) :=
      Subgroup.commutator_le.mp hNQ' _ ⟨g.left, trivial, rfl⟩ _ ⟨_, hq_mem, rfl⟩
    rcases hcomm_mem with ⟨m, hm, hm_eq⟩
    have hpart2 : (inl g.left * inr g.right) * inr s.right * (inl g.left * inr g.right)⁻¹ ∈
        semiProdSubgroup φ N' Q' := by
      rw [hconjR, ← hm_eq]
      exact (semiProdSubgroup φ N' Q').mul_mem
        (inl_mem_semiProdSubgroup φ hm)
        (inr_mem_semiProdSubgroup φ hq_mem)
    have hp1 : (inl g.left * inr g.right) * inl s.left * (inl g.left * inr g.right)⁻¹ ∈
        semiProdSubgroup φ N' Q' := by
      rcases hN'_G.conj_mem _ ⟨s.left, hsL, rfl⟩ (inl g.left * inr g.right) with ⟨n₁, hn₁, hn₁_eq⟩
      rw [← hn₁_eq]
      exact inl_mem_semiProdSubgroup φ hn₁
    have hmul : (inl g.left * inr g.right : N ⋊[φ] Q) * (inl s.left * inr s.right) *
        (inl g.left * inr g.right)⁻¹ =
        ((inl g.left * inr g.right) * inl s.left * (inl g.left * inr g.right)⁻¹) *
        ((inl g.left * inr g.right) * inr s.right * (inl g.left * inr g.right)⁻¹) := by
      group
    rw [hmul]
    exact (semiProdSubgroup φ N' Q').mul_mem hp1 hpart2

/-- Characterization of normality of `N' ⋊ Q'` in `G = N ⋊[φ] Q` via `(N'.map inl).Normal`,
`Q'.Normal`, and `[N, Q'] ≤ N'`. -/
theorem cor_normal_subgroups {N' : Subgroup N} {Q' : Subgroup Q}
    (hact : ∀ q ∈ Q', ∀ n ∈ N', φ q n ∈ N') :
    (semiProdSubgroup φ N' Q').Normal ↔
      (N'.map (inl : N →* N ⋊[φ] Q)).Normal ∧ Q'.Normal ∧
      ⁅(⊤ : Subgroup N).map (inl : N →* N ⋊[φ] Q), Q'.map (inr : Q →* N ⋊[φ] Q)⁆ ≤
        N'.map (inl : N →* N ⋊[φ] Q) := by
  rw [prop_normal_subgroups hact, normal_map_inl_iff_comm]
  tauto

/-- The commutator subgroup `[N, Q]` inside `N ⋊[φ] Q` is normal in `N ⋊[φ] Q`. -/
theorem normal_commutator_inl_inr :
    (⁅(⊤ : Subgroup N).map (inl : N →* N ⋊[φ] Q),
      (⊤ : Subgroup Q).map (inr : Q →* N ⋊[φ] Q)⁆).Normal := by
  let C : Subgroup (N ⋊[φ] Q) :=
    ⁅(⊤ : Subgroup N).map (inl : N →* N ⋊[φ] Q), (⊤ : Subgroup Q).map (inr : Q →* N ⋊[φ] Q)⁆
  have hC_le_N : C ≤ (⊤ : Subgroup N).map (inl : N →* N ⋊[φ] Q) := by
    rw [Subgroup.commutator_le]
    rintro _ ⟨n, -, rfl⟩ _ ⟨q, -, rfl⟩
    rw [commutator_inl_inr]
    exact ⟨_, trivial, rfl⟩
  let N' : Subgroup N := C.comap inl
  have hN'_map : N'.map (inl : N →* N ⋊[φ] Q) = C := by
    rw [Subgroup.map_comap_eq, MonoidHom.range_eq_map, inf_of_le_right hC_le_N]
  have hcomm_mem : ∀ (n : N) (q : Q), n * (φ q n)⁻¹ ∈ N' := by
    intro n q
    change inl (n * (φ q n)⁻¹) ∈ C
    rw [← commutator_inl_inr]
    exact Subgroup.commutator_mem_commutator ⟨n, trivial, rfl⟩ ⟨q, trivial, rfl⟩
  have hC_eq_closure : C = (Subgroup.closure { x : N | ∃ (n : N) (q : Q), n * (φ q n)⁻¹ = x }).map
      inl := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.commutator_le]
      rintro _ ⟨n, -, rfl⟩ _ ⟨q, -, rfl⟩
      rw [commutator_inl_inr]
      exact ⟨_, Subgroup.subset_closure ⟨n, q, rfl⟩, rfl⟩
    · rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      rintro _ ⟨n, q, rfl⟩
      exact hcomm_mem n q
  change C.Normal
  rw [← hN'_map, normal_map_inl_iff]
  have hN'_eq : N' = Subgroup.closure { x : N | ∃ (n : N) (q : Q), n * (φ q n)⁻¹ = x } := by
    apply Subgroup.map_injective (inl_injective (φ := φ))
    rw [hN'_map, hC_eq_closure]
  refine ⟨⟨fun x hx a ↦ ?_⟩, fun y x hx ↦ ?_⟩
  · rw [hN'_eq] at hx
    have hconj_le : Subgroup.closure { x : N | ∃ (n : N) (q : Q), n * (φ q n)⁻¹ = x } ≤
        N'.comap (MulAut.conj a).toMonoidHom := by
      rw [Subgroup.closure_le]
      rintro _ ⟨n, q, rfl⟩
      change a * (n * (φ q n)⁻¹) * a⁻¹ ∈ N'
      have hid : a * (n * (φ q n)⁻¹) * a⁻¹ =
          ((a * n) * (φ q (a * n))⁻¹) * (a * (φ q a)⁻¹)⁻¹ := by
        simp [map_mul, mul_assoc]
      rw [hid]
      exact N'.mul_mem (hcomm_mem (a * n) q) (N'.inv_mem (hcomm_mem a q))
    exact hconj_le hx
  · rw [hN'_eq] at hx
    have hact_le : Subgroup.closure { x : N | ∃ (n : N) (q : Q), n * (φ q n)⁻¹ = x } ≤
        N'.comap (φ y).toMonoidHom := by
      rw [Subgroup.closure_le]
      rintro _ ⟨n, q, rfl⟩
      change φ y (n * (φ q n)⁻¹) ∈ N'
      have hid : φ y (n * (φ q n)⁻¹) = (φ y n) * (φ (y * q * y⁻¹) (φ y n))⁻¹ := by
        simp [map_mul, mul_assoc]
      rw [hid]
      exact hcomm_mem (φ y n) (y * q * y⁻¹)
    exact hact_le hx

/-- For any normal subgroup `Q' ◁ Q`, the subgroup `[N, Q] ⋊ Q'` is normal in `N ⋊[φ] Q`. -/
theorem cor_normal_subgroups_commutator {Q' : Subgroup Q} (hQ' : Q'.Normal) :
    (⁅(⊤ : Subgroup N).map (inl : N →* N ⋊[φ] Q),
      (⊤ : Subgroup Q).map (inr : Q →* N ⋊[φ] Q)⁆ ⊔
      Q'.map (inr : Q →* N ⋊[φ] Q)).Normal := by
  let C : Subgroup (N ⋊[φ] Q) :=
    ⁅(⊤ : Subgroup N).map (inl : N →* N ⋊[φ] Q), (⊤ : Subgroup Q).map (inr : Q →* N ⋊[φ] Q)⁆
  have hC_le_N : C ≤ (⊤ : Subgroup N).map (inl : N →* N ⋊[φ] Q) := by
    rw [Subgroup.commutator_le]
    rintro _ ⟨n, -, rfl⟩ _ ⟨q, -, rfl⟩
    rw [commutator_inl_inr]
    exact ⟨_, trivial, rfl⟩
  let N' : Subgroup N := C.comap inl
  have hN'_map : N'.map (inl : N →* N ⋊[φ] Q) = C := by
    rw [Subgroup.map_comap_eq, MonoidHom.range_eq_map, inf_of_le_right hC_le_N]
  have hN'_norm : (N'.map (inl : N →* N ⋊[φ] Q)).Normal := hN'_map ▸ normal_commutator_inl_inr
  have hact : ∀ q ∈ Q', ∀ n ∈ N', φ q n ∈ N' :=
    fun q _ n hn ↦ ((normal_map_inl_iff N').mp hN'_norm).2 q n hn
  change (C ⊔ Q'.map (inr : Q →* N ⋊[φ] Q)).Normal
  rw [← hN'_map, ← semiProdSubgroup_def]
  refine (cor_normal_subgroups hact).mpr ⟨hN'_norm, hQ', ?_⟩
  rw [hN'_map]
  exact Subgroup.commutator_mono le_rfl (Subgroup.map_mono le_top)

private lemma conj_inl_smul_map_inr_of_mem_centralizerInN {H' : Subgroup Q} {c : N}
    (hc : c ∈ centralizerInN φ H') :
    MulAut.conj (inl c : N ⋊[φ] Q) • (H'.map (inr : Q →* N ⋊[φ] Q)) =
      H'.map (inr : Q →* N ⋊[φ] Q) := by
  rw [mem_centralizerInN] at hc
  ext z
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
    MulAut.conj_inv_apply, Subgroup.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨h, hh, heq⟩
    have hright : z.right = h := by
      simpa using (congr_arg SemidirectProduct.right heq).symm
    have hleft : z.left = 1 := by
      have hstep : c⁻¹ * z.left * φ z.right c = 1 := by
        simpa [mul_assoc] using (congr_arg SemidirectProduct.left heq).symm
      rw [hright, hc h hh] at hstep
      calc
        z.left = c * (c⁻¹ * z.left * c) * c⁻¹ := by group
        _ = c * 1 * c⁻¹ := by rw [hstep]
        _ = 1 := by group
    exact ⟨h, hh, SemidirectProduct.ext hleft.symm hright.symm⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h, hh, SemidirectProduct.ext (by simp [hc h hh]) (by simp)⟩

/-- For `G = N ⋊[φ] Q`, a normal subgroup `H' ◁ Q`, and a left coset transversal `T ⊆ N` of
`C_N(H')` in `N`:
1. `{ MulAut.conj (inl t) • H'.map inr | t ∈ T }` is the complete and irredundant set of
   conjugates of `H'.map inr` in `G`.
2. `Subgroup.normalizer (H'.map inr) = semiProdSubgroup φ (centralizerInN φ H') ⊤`. -/
theorem prop_complete_conjugates {H' : Subgroup Q} (hH' : H'.Normal)
    {T : Set N} (hT : Subgroup.IsComplement T (centralizerInN φ H' : Set N)) :
    (Set.InjOn (fun t : N ↦
        MulAut.conj (inl t : N ⋊[φ] Q) • (H'.map (inr : Q →* N ⋊[φ] Q))) T ∧
      (fun t : N ↦
        MulAut.conj (inl t : N ⋊[φ] Q) • (H'.map (inr : Q →* N ⋊[φ] Q))) '' T =
        { K : Subgroup (N ⋊[φ] Q) |
          ∃ g : N ⋊[φ] Q, MulAut.conj g • H'.map (inr : Q →* N ⋊[φ] Q) = K }) ∧
    Subgroup.normalizer ((H'.map (inr : Q →* N ⋊[φ] Q) : Subgroup (N ⋊[φ] Q)) : Set (N ⋊[φ] Q)) =
      semiProdSubgroup φ (centralizerInN φ H') ⊤ := by
  have hconj_inr : ∀ y : Q,
      MulAut.conj (inr y : N ⋊[φ] Q) • (H'.map (inr : Q →* N ⋊[φ] Q)) =
        H'.map (inr : Q →* N ⋊[φ] Q) := by
    intro y
    ext z
    simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
      MulAut.conj_inv_apply, Subgroup.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨h, hh, heq⟩
      have hleft : z.left = 1 := by
        have hl : (φ y)⁻¹ z.left = 1 := by simpa using (congr_arg SemidirectProduct.left heq).symm
        exact (map_eq_one_iff (φ y)⁻¹ (MulEquiv.injective _)).mp hl
      have hright : z.right = y * h * y⁻¹ := by
        have hr : y⁻¹ * (z.right * y) = h := by
          simpa [mul_assoc] using (congr_arg SemidirectProduct.right heq).symm
        calc
          z.right = y * (y⁻¹ * (z.right * y)) * y⁻¹ := by group
          _ = y * h * y⁻¹ := by rw [hr]
      exact ⟨y * h * y⁻¹, hH'.conj_mem h hh y, SemidirectProduct.ext hleft.symm hright.symm⟩
    · rintro ⟨h, hh, rfl⟩
      refine ⟨y⁻¹ * h * y, by simpa using hH'.conj_mem h hh y⁻¹, ?_⟩
      exact SemidirectProduct.ext (by simp) (by simp [mul_assoc])
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    have hdiff : t₁⁻¹ * t₂ ∈ centralizerInN φ H' := by
      rw [mem_centralizerInN]
      intro h hh
      have hmem2 : MulAut.conj (inl t₂ : N ⋊[φ] Q) (inr h) ∈
          MulAut.conj (inl t₁ : N ⋊[φ] Q) • (H'.map inr : Subgroup (N ⋊[φ] Q)) := by
        dsimp only at heq
        rw [heq]
        exact ⟨inr h, ⟨h, hh, rfl⟩, rfl⟩
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hmem2
      rcases hmem2 with ⟨h', -, heqh⟩
      have hleft := (congr_arg SemidirectProduct.left heqh).symm
      simp only [MulAut.smul_def, MulAut.conj_inv_apply, MulAut.conj_apply, mul_left, mul_right,
        left_inl, right_inl, map_one, MulAut.one_apply, left_inr, right_inr, inv_left, inv_right,
        inv_one, mul_one, one_mul] at hleft
      have hmul : t₁⁻¹ * (t₂ * (φ h t₂)⁻¹ * φ h t₁) = 1 := by simpa [mul_assoc] using hleft
      have h1 : t₁ = t₂ * (φ h t₂)⁻¹ * φ h t₁ := inv_mul_eq_one.mp hmul
      have h2 : (φ h t₁)⁻¹ * φ h t₂ =
          t₁⁻¹ * (t₂ * (φ h t₂)⁻¹ * φ h t₁) * (φ h t₁)⁻¹ * φ h t₂ := by
        rw [← h1]; group
      calc
        φ h (t₁⁻¹ * t₂) = (φ h t₁)⁻¹ * φ h t₂ := by simp
        _ = t₁⁻¹ * (t₂ * (φ h t₂)⁻¹ * φ h t₁) * (φ h t₁)⁻¹ * φ h t₂ := h2
        _ = t₁⁻¹ * t₂ := by group
    obtain ⟨_, _, huniq⟩ := Subgroup.isComplement_iff_existsUnique.mp hT t₂
    have h1 : (⟨⟨t₂, ht₂⟩, ⟨1, (centralizerInN φ H').one_mem⟩⟩ :
        T × centralizerInN φ H').1.1 *
        (⟨⟨t₂, ht₂⟩, ⟨1, (centralizerInN φ H').one_mem⟩⟩ :
        T × centralizerInN φ H').2.1 = t₂ := by simp
    have h2 : (⟨⟨t₁, ht₁⟩, ⟨t₁⁻¹ * t₂, hdiff⟩⟩ :
        T × centralizerInN φ H').1.1 *
        (⟨⟨t₁, ht₁⟩, ⟨t₁⁻¹ * t₂, hdiff⟩⟩ :
        T × centralizerInN φ H').2.1 = t₂ := by simp
    have hp := (huniq _ h1).trans (huniq _ h2).symm
    exact (congr_arg (fun x : T × centralizerInN φ H' ↦ (x.1 : N)) hp).symm
  · ext K
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, _, rfl⟩
      exact ⟨inl t, rfl⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨⟨⟨t, ht⟩, ⟨c, hc⟩⟩, htc, _⟩ :=
        Subgroup.isComplement_iff_existsUnique.mp hT g.left
      refine ⟨t, ht, ?_⟩
      calc
        MulAut.conj (inl t) • (H'.map inr : Subgroup (N ⋊[φ] Q))
            = MulAut.conj (inl t) • (MulAut.conj (inl c) •
                (MulAut.conj (inr g.right) • (H'.map inr : Subgroup (N ⋊[φ] Q)))) := by
              rw [hconj_inr, conj_inl_smul_map_inr_of_mem_centralizerInN hc]
        _ = MulAut.conj (inl t * inl c * inr g.right) •
              (H'.map inr : Subgroup (N ⋊[φ] Q)) := by
              rw [smul_smul, smul_smul, ← map_mul, ← map_mul]
        _ = MulAut.conj g • (H'.map inr : Subgroup (N ⋊[φ] Q)) := by
              have hg : inl t * inl c * inr g.right = g := by
                rw [← map_mul, htc, inl_left_mul_inr_right]
              rw [hg]
  · have hact : ∀ q ∈ (⊤ : Subgroup Q), ∀ n ∈ centralizerInN φ H',
        φ q n ∈ centralizerInN φ H' := by
      intro q _ n hn
      rw [mem_centralizerInN] at hn ⊢
      intro h hh
      calc
        φ h (φ q n) = φ (h * q) n := by simp
        _ = φ (q * (q⁻¹ * h * q)) n := by group
        _ = φ q (φ (q⁻¹ * h * q) n) := by simp
        _ = φ q n := by rw [hn _ (by simpa using hH'.conj_mem h hh q⁻¹)]
    ext g
    rw [Subgroup.mem_set_normalizer_iff, mem_semiProdSubgroup_iff φ hact]
    simp only [SetLike.mem_coe, Subgroup.mem_top, and_true, mem_centralizerInN, Subgroup.mem_map]
    refine ⟨fun hg h hh ↦ ?_, fun hg z ↦ ?_⟩
    · have h1 : ∀ u ∈ H', φ (g.right * u * g.right⁻¹) g.left⁻¹ = g.left⁻¹ := by
        intro u hu
        rcases (hg (inr u)).mp ⟨u, hu, rfl⟩ with ⟨u', -, hequ⟩
        have hlu : (g * inr u * g⁻¹).left = 1 := by
          simpa using (congr_arg SemidirectProduct.left hequ).symm
        have hr : (g * inr u).right = g.right * u := by simp
        have hstep : g.left * φ (g.right * u * g.right⁻¹) g.left⁻¹ = 1 := by
          simpa [mul_left, inv_left, hr, map_mul, mul_assoc] using hlu
        exact mul_left_cancel (hstep.trans (mul_inv_cancel g.left).symm)
      have h3 := h1 (g.right⁻¹ * h * g.right) (by simpa using hH'.conj_mem h hh g.right⁻¹)
      have hconj : g.right * (g.right⁻¹ * h * g.right) * g.right⁻¹ = h := by group
      rw [hconj, map_inv] at h3
      exact inv_injective h3
    · refine ⟨?_, ?_⟩
      · rintro ⟨h, hh, rfl⟩
        have hconj_mem : g.right * h * g.right⁻¹ ∈ H' := hH'.conj_mem h hh g.right
        have hfix := hg (g.right * h * g.right⁻¹) hconj_mem
        refine ⟨g.right * h * g.right⁻¹, hconj_mem, ?_⟩
        refine SemidirectProduct.ext ?_ (by simp [mul_assoc])
        have hl : (g * inr h * g⁻¹).left = g.left * (φ (g.right * h * g.right⁻¹) g.left)⁻¹ := by
          simp [mul_left, inv_left, map_mul, mul_assoc]
        rw [hl, hfix, mul_inv_cancel, left_inr]
      · rintro ⟨h, hh, heq⟩
        have hz : z = g⁻¹ * inr h * g := by
          calc
            z = g⁻¹ * (g * z * g⁻¹) * g := by group
            _ = g⁻¹ * inr h * g := by rw [← heq]
        refine ⟨g.right⁻¹ * h * g.right, by simpa using hH'.conj_mem h hh g.right⁻¹, ?_⟩
        rw [hz]
        refine SemidirectProduct.ext ?_ (by simp [mul_assoc])
        have hl : (g⁻¹ * inr h * g).left = (φ g.right)⁻¹ (g.left⁻¹ * φ h g.left) := by
          have hr : (g⁻¹ * inr h).right = g.right⁻¹ * h := by simp
          simp [mul_left, inv_left, hr, map_mul]
        rw [hl, hg h hh, inv_mul_cancel, map_one, left_inr]

/-- If `H' ◁ Q`, `N' ≤ N` satisfies `(N'.map inl).Normal`, and `N'` contains a transversal of
`C_N(H')` in `N`, then `N' ⋊ H'` is normal in `N ⋊[φ] Q`. -/
theorem cor_complete_conjugates {H' : Subgroup Q} (hH' : H'.Normal) {N' : Subgroup N}
    (hN' : (N'.map (inl : N →* N ⋊[φ] Q)).Normal)
    (htrans : ContainsTransversal N' (centralizerInN φ H')) :
    (semiProdSubgroup φ N' H').Normal := by
  have hact : ∀ q ∈ H', ∀ n ∈ N', φ q n ∈ N' :=
    fun q _ n hn ↦ ((normal_map_inl_iff N').mp hN').2 q n hn
  rw [cor_normal_subgroups hact]
  refine ⟨hN', hH', ?_⟩
  rw [Subgroup.commutator_le]
  rintro _ ⟨n, -, rfl⟩ _ ⟨h, hh, rfl⟩
  obtain ⟨a, ha, c, hc, rfl⟩ := containsTransversal_iff_mul_eq.mp htrans n
  have hcomm : a * c * (φ h (a * c))⁻¹ = a * (φ h a)⁻¹ := by
    simp [(mem_centralizerInN φ).mp hc h hh, mul_assoc]
  rw [commutator_inl_inr, hcomm]
  exact ⟨a * (φ h a)⁻¹, N'.mul_mem ha (N'.inv_mem (hact h hh a ha)), rfl⟩

end SemidirectNormalAPI

section ErrataCounterexamples

/-- Counterexample showing that in `cGroupSemidirect 3 2 2` (`C_3 ⋊ C_2 ≅ S_3`), taking
`N' = ⊥` and `Q' = ⊤` satisfies `(N'.map inl).Normal`, `Q'.Normal`, and `[N', Q] ≤ N'`, yet
`semiProdSubgroup φ N' Q'` is not normal in `G`. -/
theorem counterexample_cor_normal_subgroups_unrepaired :
    ∃ (hr : 2 ^ 2 ≡ 1 [MOD 3]),
      let φ := cGroupAction 3 2 2 hr
      let G := cGroupSemidirect 3 2 2 hr
      let N' : Subgroup (Multiplicative (ZMod 3)) := ⊥
      let Q' : Subgroup (Multiplicative (ZMod 2)) := ⊤
      (∀ q ∈ Q', ∀ n ∈ N', φ q n ∈ N') ∧
      (N'.map (inl : Multiplicative (ZMod 3) →* G)).Normal ∧
      Q'.Normal ∧
      ⁅N'.map (inl : Multiplicative (ZMod 3) →* G),
        (⊤ : Subgroup (Multiplicative (ZMod 2))).map (inr : Multiplicative (ZMod 2) →* G)⁆ ≤
        N'.map (inl : Multiplicative (ZMod 3) →* G) ∧
      ¬ (semiProdSubgroup φ N' Q').Normal := by
  have hr : 2 ^ 2 ≡ 1 [MOD 3] := by decide
  refine ⟨hr, ?_⟩
  dsimp only
  let φ := cGroupAction 3 2 2 hr
  let G := cGroupSemidirect 3 2 2 hr
  have hact : ∀ q ∈ (⊤ : Subgroup (Multiplicative (ZMod 2))),
      ∀ n ∈ (⊥ : Subgroup (Multiplicative (ZMod 3))),
      φ q n ∈ (⊥ : Subgroup (Multiplicative (ZMod 3))) := by
    intro q _ n hn
    rw [Subgroup.mem_bot] at hn ⊢
    simp [hn]
  refine ⟨hact, ?_, inferInstance, ?_, ?_⟩
  · simp only [Subgroup.map_bot]
    exact inferInstance
  · simp
  · intro hnorm
    have hcomm := ((cor_normal_subgroups hact).mp hnorm).2.2
    have hmem := Subgroup.commutator_le.mp hcomm _ ⟨Multiplicative.ofAdd (1 : ZMod 3), trivial,
      rfl⟩ _ ⟨Multiplicative.ofAdd (1 : ZMod 2), trivial, rfl⟩
    rw [commutator_inl_inr, Subgroup.map_bot, Subgroup.mem_bot] at hmem
    have hleft : Multiplicative.ofAdd (1 : ZMod 3) *
        (φ (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 3)))⁻¹ = 1 :=
      inl_injective hmem
    have hadd := congr_arg Multiplicative.toAdd hleft
    dsimp only [φ] at hadd
    simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_cGroupAction_apply, toAdd_one] at hadd
    revert hadd
    decide

private def swapZeroOneSubgroup : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := { g : Equiv.Perm (Fin 3) | g = 1 ∨ g = Equiv.swap 0 1 }
  mul_mem' {a b} ha hb := by
    change a = 1 ∨ a = Equiv.swap 0 1 at ha
    change b = 1 ∨ b = Equiv.swap 0 1 at hb
    change a * b = 1 ∨ a * b = Equiv.swap 0 1
    revert a b ha hb
    decide
  one_mem' := Or.inl rfl
  inv_mem' {a} ha := by
    change a = 1 ∨ a = Equiv.swap 0 1 at ha
    change a⁻¹ = 1 ∨ a⁻¹ = Equiv.swap 0 1
    revert a ha
    decide

private lemma zpowers_swap_zero_one_eq :
    Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) = swapZeroOneSubgroup := by
  refine le_antisymm (Subgroup.zpowers_le.mpr (Or.inr rfl)) fun g hg ↦ ?_
  rcases hg with rfl | rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.mem_zpowers _

/-- Counterexample on `C_5 × S_3` (`gcd(|C_5|, |S_3|) = gcd(5, 6) = 1`) showing that a non-normal
subgroup `Q' = ⟨swap 0 1⟩ ≤ S_3 = C_Q(N)` is contained in `C_Q(N)` yet its image `Q'.map inr` is
not normal in `C_5 ⋊ S_3`. -/
theorem counterexample_split_extension_centralizer_not_normal :
    let φ : Equiv.Perm (Fin 3) →* MulAut (Multiplicative (ZMod 5)) := 1
    let Q' : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 1)
    Nat.Coprime (Nat.card (Multiplicative (ZMod 5))) (Nat.card (Equiv.Perm (Fin 3))) ∧
    Q' ≤ centralizerInQ φ ∧
    ¬ (Q'.map (inr : Equiv.Perm (Fin 3) →* Multiplicative (ZMod 5) ⋊[φ] Equiv.Perm (Fin 3))).Normal
    := by
  intro φ Q'
  refine ⟨?_, fun q _ ↦ (mem_centralizerInQ φ).mpr rfl, ?_⟩
  · have hN : Nat.card (Multiplicative (ZMod 5)) = 5 := by simp
    have hQ : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card]
      decide
    rw [hN, hQ]
    decide
  · rw [normal_map_inr_iff]
    rintro ⟨-, hQ'⟩
    have hconj := hQ'.conj_mem (Equiv.swap 0 1) (Subgroup.mem_zpowers _) (Equiv.swap 0 2)
    dsimp only [Q'] at hconj
    rw [zpowers_swap_zero_one_eq] at hconj
    have hnot : ¬ (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ = 1 ∨
        Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ = Equiv.swap 0 1) := by
      decide
    exact hnot hconj

/-- Counterexample on `S_3 ⋊ C_2` showing that under the left conjugation convention
`a ^ x = x * a * x⁻¹`, a right coset transversal `T` of `C_N(H')` in `N` need not parametrize the
conjugates of `H'` injectively. -/
theorem counterexample_complete_conjugates_right_transversal :
    let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 1)
    let φ : H →* MulAut (Equiv.Perm (Fin 3)) := MulAut.conj.comp H.subtype
    let H' : Subgroup H := ⊤
    ∃ T : Set (Equiv.Perm (Fin 3)),
      H'.Normal ∧
      Subgroup.IsComplement (centralizerInN φ H' : Set (Equiv.Perm (Fin 3))) T ∧
      ¬ Set.InjOn (fun t : Equiv.Perm (Fin 3) ↦
          MulAut.conj (inl t : Equiv.Perm (Fin 3) ⋊[φ] H) •
            (H'.map (inr : H →* Equiv.Perm (Fin 3) ⋊[φ] H))) T := by
  dsimp only
  let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 1)
  let φ : H →* MulAut (Equiv.Perm (Fin 3)) := MulAut.conj.comp H.subtype
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let T : Set (Equiv.Perm (Fin 3)) := {1, τ * σ, σ ^ 2}
  have hH_iff : ∀ x : Equiv.Perm (Fin 3), x ∈ H ↔ x = 1 ∨ x = τ := by
    intro x
    change x ∈ Subgroup.zpowers (Equiv.swap 0 1) ↔ _
    rw [zpowers_swap_zero_one_eq]
    rfl
  have hC : centralizerInN φ (⊤ : Subgroup H) = H := by
    ext g
    simp only [mem_centralizerInN, Subgroup.mem_top, forall_true_left, Subtype.forall, hH_iff]
    constructor
    · intro hg
      have hτ : τ * g * τ⁻¹ = g := hg τ (Or.inr rfl)
      have hcases : ∀ x : Equiv.Perm (Fin 3), τ * x * τ⁻¹ = x → x = 1 ∨ x = τ := by decide
      exact hcases g hτ
    · rintro (rfl | rfl) k (rfl | rfl)
      · change (1 : Equiv.Perm (Fin 3)) * 1 * 1⁻¹ = 1; group
      · change τ * 1 * τ⁻¹ = 1; group
      · change (1 : Equiv.Perm (Fin 3)) * τ * 1⁻¹ = τ; group
      · change τ * τ * τ⁻¹ = τ; group
  refine ⟨T, inferInstance, ?_, ?_⟩
  · rw [hC, Subgroup.isComplement_iff_existsUnique]
    have hex : ∀ g : Equiv.Perm (Fin 3),
        ∃ p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3),
          (p.1 = 1 ∨ p.1 = τ) ∧ (p.2 = 1 ∨ p.2 = τ * σ ∨ p.2 = σ ^ 2) ∧ p.1 * p.2 = g := by
      decide
    have huniq : ∀ p q : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3),
        (p.1 = 1 ∨ p.1 = τ) → (p.2 = 1 ∨ p.2 = τ * σ ∨ p.2 = σ ^ 2) →
        (q.1 = 1 ∨ q.1 = τ) → (q.2 = 1 ∨ q.2 = τ * σ ∨ q.2 = σ ^ 2) →
        p.1 * p.2 = q.1 * q.2 → p = q := by
      decide
    intro g
    obtain ⟨⟨c, t⟩, hc, ht, hmul⟩ := hex g
    refine ⟨⟨⟨c, (hH_iff c).mpr hc⟩, ⟨t, ht⟩⟩, hmul, ?_⟩
    rintro ⟨⟨c₂, hc₂⟩, ⟨t₂, ht₂⟩⟩ hmul₂
    have hp := huniq (c₂, t₂) (c, t) ((hH_iff c₂).mp hc₂) ht₂ hc ht (hmul₂.trans hmul.symm)
    exact Prod.ext (Subtype.ext (congr_arg Prod.fst hp)) (Subtype.ext (congr_arg Prod.snd hp))
  · intro hinj
    have ht₁ : τ * σ ∈ T := Or.inr (Or.inl rfl)
    have ht₂ : σ ^ 2 ∈ T := Or.inr (Or.inr rfl)
    have hconj_eq : MulAut.conj (inl (τ * σ) : Equiv.Perm (Fin 3) ⋊[φ] H) •
        ((⊤ : Subgroup H).map (inr : H →* Equiv.Perm (Fin 3) ⋊[φ] H)) =
        MulAut.conj (inl (σ ^ 2) : Equiv.Perm (Fin 3) ⋊[φ] H) •
        ((⊤ : Subgroup H).map (inr : H →* Equiv.Perm (Fin 3) ⋊[φ] H)) := by
      have hdiff : (τ * σ)⁻¹ * σ ^ 2 ∈ centralizerInN φ (⊤ : Subgroup H) := by
        rw [hC, hH_iff]
        right
        decide
      have hfix : MulAut.conj (inl ((τ * σ)⁻¹ * σ ^ 2) : Equiv.Perm (Fin 3) ⋊[φ] H) •
          ((⊤ : Subgroup H).map (inr : H →* Equiv.Perm (Fin 3) ⋊[φ] H)) =
          (⊤ : Subgroup H).map (inr : H →* Equiv.Perm (Fin 3) ⋊[φ] H) :=
        conj_inl_smul_map_inr_of_mem_centralizerInN hdiff
      calc
        MulAut.conj (inl (τ * σ) : Equiv.Perm (Fin 3) ⋊[φ] H) •
              ((⊤ : Subgroup H).map (inr : H →* Equiv.Perm (Fin 3) ⋊[φ] H))
            = MulAut.conj (inl (τ * σ) : Equiv.Perm (Fin 3) ⋊[φ] H) •
                (MulAut.conj (inl ((τ * σ)⁻¹ * σ ^ 2) : Equiv.Perm (Fin 3) ⋊[φ] H) •
                ((⊤ : Subgroup H).map (inr : H →* Equiv.Perm (Fin 3) ⋊[φ] H))) := by rw [hfix]
        _ = MulAut.conj (inl (σ ^ 2) : Equiv.Perm (Fin 3) ⋊[φ] H) •
              ((⊤ : Subgroup H).map (inr : H →* Equiv.Perm (Fin 3) ⋊[φ] H)) := by
              rw [smul_smul, ← map_mul, ← map_mul, mul_inv_cancel_left]
    have heq := hinj ht₁ ht₂ hconj_eq
    have hne : τ * σ ≠ σ ^ 2 := by decide
    exact hne heq

end ErrataCounterexamples

end Papers.arxiv_2606_08591
