module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Boolean degree one functions
   on the Grassmann scheme", arXiv:2606.23465, https://arxiv.org/abs/2606.23465. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23465.Defs
public import Papers.arxiv_2606_23465.Coeffs

import Papers.arxiv_2606_23465.Lines
import PaperLib.Combinatorics.SimpleGraph.GrassmannGraph
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subspace Restriction and Classification of Boolean Degree One Functions

Formalizes Section 4 (`exposition.tex:374-487`) of Yuval Filmus,
*Boolean degree one functions on the Grassmann scheme* (`arXiv:2606.23465v2`), proving under
standard Lean axioms `dot_step`, `dot_step_both`,
and `grassmann_is_dot` / `exists_nat_dot`.

## Main declarations

- `Papers.arxiv_2606_23465.dot_step`
- `Papers.arxiv_2606_23465.dot_step_both`
- `Papers.arxiv_2606_23465.nMain`, `Papers.arxiv_2606_23465.grassmann_is_dot`, and
  `Papers.arxiv_2606_23465.exists_nat_dot`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23465

open scoped BigOperators

/-! ### 1. Subspace Extension and Separation Helpers -/

section SubspaceLinearHelpers

private lemma span_singleton_le_of_mem {F V : Type*} [Ring F] [AddCommGroup V] [Module F V]
    {v : V} {S : Submodule F V} (hv : v ∈ S) : Submodule.span F {v} ≤ S :=
  Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)

private lemma exists_mem_ne_zero_of_finrank_pos {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {S : Submodule F V} (h : 0 < Module.finrank F S) :
    ∃ v ∈ S, v ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot fun hbot ↦ by rw [hbot, finrank_bot] at h; omega

private lemma point_inf_eq_bot_of_ne {F : Type*} [Field F] {n : ℕ}
    {p₁ p₂ : GrassmannPoint F n} (hne : p₁ ≠ p₂) : p₁.1 ⊓ p₂.1 = ⊥ := by
  by_contra hbot
  have hne0 : Module.finrank F ↥(p₁.1 ⊓ p₂.1) ≠ 0 := fun h0 ↦ hbot (Submodule.finrank_eq_zero.mp h0)
  have hle1 : Module.finrank F ↥(p₁.1 ⊓ p₂.1) ≤ 1 :=
    (Submodule.finrank_mono (inf_le_left : p₁.1 ⊓ p₂.1 ≤ p₁.1)).trans_eq p₁.2
  exact hne (Subtype.ext ((Submodule.eq_of_le_of_finrank_eq (inf_le_left : p₁.1 ⊓ p₂.1 ≤ p₁.1)
    (by have := p₁.2; omega)).symm.trans (Submodule.eq_of_le_of_finrank_eq
    (inf_le_right : p₁.1 ⊓ p₂.1 ≤ p₂.1) (by have := p₂.2; omega))))

private lemma exists_slice_le_subspace {F : Type*} [Field F] {n k : ℕ}
    {A U : Submodule F (Fin n → F)} (hAU : A ≤ U)
    (hA : Module.finrank F A ≤ k) (hkU : k ≤ Module.finrank F U) :
    ∃ W : GrassmannScheme F n k, A ≤ W.1 ∧ W.1 ≤ U := by
  let A' : Submodule F U := A.comap U.subtype
  have hA'_dim := (Submodule.comapSubtypeEquivOfLe hAU).finrank_eq
  obtain ⟨K', hK'⟩ := Submodule.exists_isCompl A'
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq A' K'
  rw [hK'.sup_eq_top, hK'.inf_eq_bot, finrank_top, finrank_bot, hA'_dim] at hgrass
  obtain ⟨L', -, hL'_dim⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F K')
    (by rw [finrank_top]; omega : k - Module.finrank F A ≤ Module.finrank F (⊤ : Submodule F K'))
  let L : Submodule F U := L'.map K'.subtype
  have hsup_dim : Module.finrank F ↥(A' ⊔ L) = k := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq A' L
    rw [disjoint_iff.mp (hK'.disjoint.mono_right (Submodule.map_subtype_le K' L')),
      finrank_bot, hA'_dim, Submodule.finrank_map_subtype_eq K' L', hL'_dim] at h; omega
  refine ⟨⟨(A' ⊔ L).map U.subtype, (Submodule.finrank_map_subtype_eq U (A' ⊔ L)).trans hsup_dim⟩,
    ?_, Submodule.map_subtype_le U (A' ⊔ L)⟩
  rw [((Submodule.map_comap_subtype U A).trans (inf_eq_right.mpr hAU)).symm]
  exact Submodule.map_mono le_sup_left

private lemma exists_slice_le_point_not_le_point {F : Type*} [Field F] {n b : ℕ}
    {U : Submodule F (Fin n → F)} (hb1 : 1 ≤ b) (hbU : b + 1 ≤ Module.finrank F U)
    {p₁ p₂ : GrassmannPoint F n} (hne : p₁ ≠ p₂) (hp₁U : p₁.1 ≤ U) (hp₂U : p₂.1 ≤ U) :
    ∃ W : GrassmannScheme F n b, W.1 ≤ U ∧ p₁.1 ≤ W.1 ∧ ¬ p₂.1 ≤ W.1 := by
  let S' : Submodule F U := (p₁.1 ⊔ p₂.1).comap U.subtype
  have hS'_dim : Module.finrank F S' = 2 := by
    rw [(Submodule.comapSubtypeEquivOfLe (sup_le hp₁U hp₂U)).finrank_eq]
    have h := Submodule.finrank_sup_add_finrank_inf_eq p₁.1 p₂.1
    rw [point_inf_eq_bot_of_ne hne, finrank_bot, p₁.2, p₂.2] at h; omega
  obtain ⟨L', hL'⟩ := Submodule.exists_isCompl S'
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S' L'
  rw [hL'.sup_eq_top, hL'.inf_eq_bot, finrank_top, finrank_bot, hS'_dim] at hgrass
  let L : Submodule F (Fin n → F) := L'.map U.subtype
  have hdisj_SL : Disjoint (p₁.1 ⊔ p₂.1) L := by
    rw [disjoint_iff]; ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot, L, Submodule.mem_map, Submodule.coe_subtype]
    refine ⟨fun ⟨hxS, y, hyL, hyx⟩ ↦ ?_,
      fun hx ↦ hx ▸ ⟨Submodule.zero_mem _, ⟨0, L'.zero_mem, rfl⟩⟩⟩
    have hy_bot : y ∈ S' ⊓ L' := ⟨by change (y : Fin n → F) ∈ p₁.1 ⊔ p₂.1; rwa [hyx], hyL⟩
    rw [hL'.inf_eq_bot, Submodule.mem_bot] at hy_bot; rw [← hyx, hy_bot]; rfl
  let K : Submodule F (Fin n → F) := p₁.1 ⊔ L
  have hK_dim : Module.finrank F K = Module.finrank F U - 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq p₁.1 L
    change Module.finrank F K + Module.finrank F ↥(p₁.1 ⊓ L) = _ at h
    rw [disjoint_iff.mp (hdisj_SL.mono_left le_sup_left), finrank_bot, p₁.2,
      Submodule.finrank_map_subtype_eq U L'] at h; omega
  have hdisj_p₂K : Disjoint p₂.1 K := by
    rw [disjoint_iff]; ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot, K, Submodule.mem_sup]
    refine ⟨fun ⟨hxp₂, a, hap₁, b', hb'L, habx⟩ ↦ ?_,
      fun hx ↦ hx ▸ ⟨p₂.1.zero_mem, ⟨0, p₁.1.zero_mem, 0, L.zero_mem, add_zero 0⟩⟩⟩
    have hb'_in : b' ∈ (p₁.1 ⊔ p₂.1) ⊓ L :=
      ⟨(eq_sub_of_add_eq' habx) ▸
        Submodule.sub_mem _ (Submodule.mem_sup_right hxp₂) (Submodule.mem_sup_left hap₁), hb'L⟩
    rw [disjoint_iff.mp hdisj_SL, Submodule.mem_bot] at hb'_in; rw [hb'_in, add_zero] at habx
    subst habx; have ha_inf : a ∈ p₁.1 ⊓ p₂.1 := ⟨hap₁, hxp₂⟩
    rwa [point_inf_eq_bot_of_ne hne, Submodule.mem_bot] at ha_inf
  obtain ⟨W, hp₁W, hWK⟩ := exists_slice_le_subspace (k := b) (U := K)
    le_sup_left (by rw [p₁.2]; exact hb1) (by omega)
  refine ⟨W, hWK.trans (sup_le hp₁U (Submodule.map_subtype_le U L')), hp₁W, fun hp₂W ↦ ?_⟩
  have hle_bot : p₂.1 ≤ p₂.1 ⊓ K := le_inf le_rfl (hp₂W.trans hWK)
  rw [disjoint_iff.mp hdisj_p₂K, le_bot_iff] at hle_bot
  have hdim := p₂.2; rw [hle_bot, finrank_bot] at hdim; omega

private lemma exists_slice_le_not_le_point_not_le_hyperplane {F : Type*} [Field F] {n b : ℕ}
    {U H : Submodule F (Fin n → F)} (hb2 : 2 ≤ b) (hbU : b + 1 ≤ Module.finrank F U)
    {p : GrassmannPoint F n} (hpU : p.1 ≤ U) (hpH : ¬ p.1 ≤ H)
    (hUH : 1 ≤ Module.finrank F ↥(U ⊓ H)) :
    ∃ W : GrassmannScheme F n b, W.1 ≤ U ∧ ¬ p.1 ≤ W.1 ∧ ¬ W.1 ≤ H := by
  obtain ⟨v, hvp, hv0⟩ := exists_mem_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank F p.1)
  have hp_span_v : p.1 = Submodule.span F {v} := (Submodule.eq_of_le_of_finrank_eq
    (span_singleton_le_of_mem hvp) ((finrank_span_singleton hv0).trans p.2.symm)).symm
  have hvH : v ∉ H := fun hvH ↦ hpH (hp_span_v ▸ span_singleton_le_of_mem hvH)
  obtain ⟨h, hhUH, hh0⟩ :=
    exists_mem_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank F ↥(U ⊓ H))
  rcases Submodule.mem_inf.mp hhUH with ⟨hhU, hhH⟩
  let u : Fin n → F := v + h
  have huU : u ∈ U := U.add_mem (hpU hvp) hhU
  have huH : u ∉ H := fun huH ↦ hvH (by simpa [u] using H.sub_mem huH hhH)
  have hu0 : u ≠ 0 := fun hu0 ↦ huH (hu0 ▸ H.zero_mem)
  have hqp : spanPoint F u hu0 ≠ p := fun heq ↦ by
    have hu_in_p : u ∈ p.1 := heq ▸ Submodule.mem_span_singleton_self u
    have hh_in_p : h ∈ p.1 := by simpa [u] using p.1.sub_mem hu_in_p hvp
    have hp_eq : p.1 = Submodule.span F {h} := (Submodule.eq_of_le_of_finrank_eq
      (span_singleton_le_of_mem hh_in_p) ((finrank_span_singleton hh0).trans p.2.symm)).symm
    exact hpH (hp_eq ▸ span_singleton_le_of_mem hhH)
  obtain ⟨W, hWU, hqW, hpW⟩ := exists_slice_le_point_not_le_point (by omega : 1 ≤ b) hbU hqp
    (span_singleton_le_of_mem huU) hpU
  refine ⟨W, hWU, hpW, fun hWH ↦ huH (hWH (hqW (Submodule.mem_span_singleton_self u)))⟩

private lemma finrank_inter_codim_one_of_not_le {F : Type*} [Field F] {n : ℕ}
    {U H : Submodule F (Fin n → F)} (hH : Module.finrank F H + 1 = n) (hnot : ¬ U ≤ H) :
    Module.finrank F ↥(U ⊓ H) + 1 = Module.finrank F U := by
  have hgt := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne (le_sup_right : H ≤ U ⊔ H) fun heq ↦ hnot (le_sup_left.trans_eq heq.symm))
  have hle : Module.finrank F ↥(U ⊔ H) ≤ n :=
    (Submodule.finrank_mono le_top).trans_eq (by rw [finrank_top, Module.finrank_fin_fun])
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U H; omega

private lemma finrank_map_mkQ_add {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (K W : Submodule F V) :
    Module.finrank F ↥(W.map (Submodule.mkQ K)) + Module.finrank F ↥(K.comap W.subtype) =
      Module.finrank F W := by
  let f : W →ₗ[F] (V ⧸ K) := (Submodule.mkQ K).comp W.subtype
  have hrange : LinearMap.range f = W.map (Submodule.mkQ K) := by ext x; simp [f, Submodule.mem_map]
  have hker : LinearMap.ker f = K.comap W.subtype := by ext x; simp [f]
  have h := LinearMap.finrank_range_add_finrank_ker f; rwa [hrange, hker] at h

private lemma le_comap_mkQ_of_le {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {K L : Submodule F V} (hKL : K ≤ L) (Q : Submodule F (V ⧸ L)) :
    K ≤ Q.comap (Submodule.mkQ L) := fun x hx ↦ by
  change Submodule.Quotient.mk x ∈ Q
  rw [(Submodule.Quotient.mk_eq_zero L).mpr (hKL hx)]; exact Q.zero_mem

end SubspaceLinearHelpers

/-! ### 2. Subspace Trivial Forms, Restriction Table, and Uniqueness -/

section SubspaceTrivialForms

private inductive SubspaceForm (F : Type*) [Field F] (n : ℕ) where
  | zero | one
  | xPos (p : GrassmannPoint F n) | xNeg (p : GrassmannPoint F n)
  | yPos (H : Submodule F (Fin n → F)) | yNeg (H : Submodule F (Fin n → F))
  | xyPos (p : GrassmannPoint F n) (H : Submodule F (Fin n → F))
  | xyNeg (p : GrassmannPoint F n) (H : Submodule F (Fin n → F))

private noncomputable def hInd {F : Type*} [Field F] {n b : ℕ}
    (H : Submodule F (Fin n → F)) (W : GrassmannScheme F n b) : ℝ :=
  @ite ℝ (W.1 ≤ H) (Classical.propDecidable _) 1 0

private lemma hInd_of_le {F : Type*} [Field F] {n b : ℕ}
    {H : Submodule F (Fin n → F)} {W : GrassmannScheme F n b} (h : W.1 ≤ H) : hInd H W = 1 := by
  classical
  simp [hInd, h]

private lemma hInd_of_not_le {F : Type*} [Field F] {n b : ℕ}
    {H : Submodule F (Fin n → F)} {W : GrassmannScheme F n b} (h : ¬ W.1 ≤ H) : hInd H W = 0 := by
  classical
  simp [hInd, h]

private noncomputable def SubspaceForm.eval {F : Type*} [Field F] {n b : ℕ}
    (φ : SubspaceForm F n) (W : GrassmannScheme F n b) : ℝ :=
  match φ with
  | .zero => 0 | .one => 1 | .xPos p => xPoint p W | .xNeg p => 1 - xPoint p W
  | .yPos H => hInd H W | .yNeg H => 1 - hInd H W
  | .xyPos p H => xPoint p W + hInd H W | .xyNeg p H => 1 - xPoint p W - hInd H W

private def SubspaceForm.ValidOn {F : Type*} [Field F] {n : ℕ}
    (φ : SubspaceForm F n) (M : Submodule F (Fin n → F)) : Prop :=
  match φ with
  | .zero | .one => True
  | .xPos p | .xNeg p => p.1 ≤ M
  | .yPos H | .yNeg H => H ≤ M ∧ Module.finrank F H + 1 = Module.finrank F M
  | .xyPos p H | .xyNeg p H =>
      p.1 ≤ M ∧ H ≤ M ∧ Module.finrank F H + 1 = Module.finrank F M ∧ ¬ p.1 ≤ H

private def SubspaceForm.IsPositive {F : Type*} [Field F] {n : ℕ} : SubspaceForm F n → Prop
  | .zero | .xPos _ | .yNeg _ | .xyNeg _ _ => True
  | .one | .xNeg _ | .yPos _ | .xyPos _ _ => False

private def SubspaceForm.neg {F : Type*} [Field F] {n : ℕ} :
    SubspaceForm F n → SubspaceForm F n
  | .zero => .one | .one => .zero | .xPos p => .xNeg p | .xNeg p => .xPos p
  | .yPos H => .yNeg H | .yNeg H => .yPos H
  | .xyPos p H => .xyNeg p H | .xyNeg p H => .xyPos p H

private noncomputable def SubspaceForm.restrict {F : Type*} [Field F] {n : ℕ}
    (φ : SubspaceForm F n) (U : Submodule F (Fin n → F)) : SubspaceForm F n := by
  classical
  exact match φ with
  | .zero => .zero | .one => .one
  | .xPos p => if p.1 ≤ U then .xPos p else .zero
  | .xNeg p => if p.1 ≤ U then .xNeg p else .one
  | .yPos H => if U ≤ H then .one else .yPos (U ⊓ H)
  | .yNeg H => if U ≤ H then .zero else .yNeg (U ⊓ H)
  | .xyPos p H => if U ≤ H then .one else if p.1 ≤ U then .xyPos p (U ⊓ H) else .yPos (U ⊓ H)
  | .xyNeg p H => if U ≤ H then .zero else if p.1 ≤ U then .xyNeg p (U ⊓ H) else .yNeg (U ⊓ H)

private lemma SubspaceForm.neg_eval {F : Type*} [Field F] {n b : ℕ}
    (φ : SubspaceForm F n) (W : GrassmannScheme F n b) : φ.neg.eval W = 1 - φ.eval W := by
  cases φ <;> simp [SubspaceForm.neg, SubspaceForm.eval] <;> ring

private lemma SubspaceForm.neg_validOn {F : Type*} [Field F] {n : ℕ}
    (φ : SubspaceForm F n) (M : Submodule F (Fin n → F)) : φ.neg.ValidOn M ↔ φ.ValidOn M := by
  cases φ <;> rfl

private lemma SubspaceForm.neg_isPositive {F : Type*} [Field F] {n : ℕ}
    (φ : SubspaceForm F n) : φ.neg.IsPositive ↔ ¬ φ.IsPositive := by
  cases φ <;> simp [SubspaceForm.neg, SubspaceForm.IsPositive]

private lemma SubspaceForm.neg_restrict {F : Type*} [Field F] {n : ℕ}
    (φ : SubspaceForm F n) (U : Submodule F (Fin n → F)) :
    φ.neg.restrict U = (φ.restrict U).neg := by
  classical
  cases φ <;> dsimp only [SubspaceForm.neg, SubspaceForm.restrict] <;> split_ifs <;> rfl

private lemma SubspaceForm.restrict_eval {F : Type*} [Field F] {n b : ℕ}
    {φ : SubspaceForm F n} {V U : Submodule F (Fin n → F)} (hφ : φ.ValidOn V)
    {W : GrassmannScheme F n b} (hWU : W.1 ≤ U) :
    (φ.restrict U).eval W = φ.eval W := by
  classical
  have hInd_inf : ∀ H : Submodule F (Fin n → F), hInd (U ⊓ H) W = hInd H W := fun H ↦ by
    by_cases hWH : W.1 ≤ H
    · rw [hInd_of_le (le_inf hWU hWH), hInd_of_le hWH]
    · rw [hInd_of_not_le (fun h ↦ hWH (h.trans inf_le_right)), hInd_of_not_le hWH]
  have hx_case : ∀ p : GrassmannPoint F n,
      ((SubspaceForm.xPos p).restrict U).eval W = (SubspaceForm.xPos p).eval W := fun p ↦ by
    dsimp only [SubspaceForm.restrict]; split_ifs with hp
    · rfl
    · simp [SubspaceForm.eval, xPoint_of_not_le (fun hpW ↦ hp (hpW.trans hWU))]
  have hy_case : ∀ H : Submodule F (Fin n → F),
      ((SubspaceForm.yPos H).restrict U).eval W = (SubspaceForm.yPos H).eval W := fun H ↦ by
    dsimp only [SubspaceForm.restrict]; split_ifs with hU
    · simp [SubspaceForm.eval, hInd_of_le (hWU.trans hU)]
    · simp [SubspaceForm.eval, hInd_inf H]
  have hxy_case : ∀ {p : GrassmannPoint F n} {H : Submodule F (Fin n → F)}, ¬ p.1 ≤ H →
      ((SubspaceForm.xyPos p H).restrict U).eval W = (SubspaceForm.xyPos p H).eval W := by
    intro p H hpH; dsimp only [SubspaceForm.restrict]; split_ifs with hU hp
    · simp [SubspaceForm.eval, xPoint_of_not_le (fun hpW ↦ hpH ((hpW.trans hWU).trans hU)),
        hInd_of_le (hWU.trans hU)]
    · simp [SubspaceForm.eval, hInd_inf H]
    · simp [SubspaceForm.eval, xPoint_of_not_le (fun hpW ↦ hp (hpW.trans hWU)), hInd_inf H]
  have hneg_step : ∀ {ψ : SubspaceForm F n},
      ((ψ.restrict U).eval W = ψ.eval W) →
      ((ψ.neg.restrict U).eval W = ψ.neg.eval W) := fun h ↦ by
    rw [SubspaceForm.neg_restrict, SubspaceForm.neg_eval, SubspaceForm.neg_eval, h]
  cases φ with
  | zero | one => rfl
  | xPos p => exact hx_case p
  | xNeg p => exact hneg_step (hx_case p)
  | yPos H => exact hy_case H
  | yNeg H => exact hneg_step (hy_case H)
  | xyPos p H => exact hxy_case hφ.2.2.2
  | xyNeg p H => exact hneg_step (hxy_case hφ.2.2.2)

private lemma SubspaceForm.restrict_validOn {F : Type*} [Field F] {n : ℕ}
    {φ : SubspaceForm F n} {V U : Submodule F (Fin n → F)}
    (hφ : φ.ValidOn V) (hUV : U ≤ V) (hdim : Module.finrank F U + 1 = Module.finrank F V) :
    (φ.restrict U).ValidOn U := by
  classical
  have hdim_inf : ∀ {H : Submodule F (Fin n → F)}, H ≤ V →
      Module.finrank F H + 1 = Module.finrank F V → ¬ U ≤ H →
      Module.finrank F ↥(U ⊓ H) + 1 = Module.finrank F U := fun {H} hHV hH_dim hU ↦ by
    have hgt := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (le_sup_right : H ≤ U ⊔ H) fun heq ↦ hU (le_sup_left.trans_eq heq.symm))
    have hsup_le := Submodule.finrank_mono (sup_le hUV hHV)
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U H; omega
  have hy_case : ∀ {H : Submodule F (Fin n → F)}, (SubspaceForm.yPos H).ValidOn V →
      ((SubspaceForm.yPos H).restrict U).ValidOn U := fun {H} hH ↦ by
    dsimp only [SubspaceForm.restrict]; split_ifs with hU
    · trivial
    · exact ⟨inf_le_left, hdim_inf hH.1 hH.2 hU⟩
  have hxy_case : ∀ {p : GrassmannPoint F n} {H : Submodule F (Fin n → F)},
      (SubspaceForm.xyPos p H).ValidOn V → ((SubspaceForm.xyPos p H).restrict U).ValidOn U := by
    intro p H ⟨_, hHV, hHV_dim, hpH⟩; dsimp only [SubspaceForm.restrict]; split_ifs with hU hpU
    · trivial
    · exact ⟨hpU, inf_le_left, hdim_inf hHV hHV_dim hU, fun hpUH ↦ hpH (hpUH.trans inf_le_right)⟩
    · exact ⟨inf_le_left, hdim_inf hHV hHV_dim hU⟩
  have hneg_valid : ∀ {ψ : SubspaceForm F n}, ((ψ.restrict U).ValidOn U) →
      (ψ.neg.restrict U).ValidOn U := fun h ↦ by
    rw [SubspaceForm.neg_restrict]; exact (SubspaceForm.neg_validOn _ U).mpr h
  cases φ with
  | zero | one => trivial
  | xPos p | xNeg p => dsimp only [SubspaceForm.restrict]; split_ifs with hp <;> [exact hp; trivial]
  | yPos H => exact hy_case hφ
  | yNeg H => exact hneg_valid (hy_case hφ)
  | xyPos p H => exact hxy_case hφ
  | xyNeg p H => exact hneg_valid (hxy_case hφ)

private lemma SubspaceForm.restrict_isPositive {F : Type*} [Field F] {n : ℕ}
    (φ : SubspaceForm F n) (U : Submodule F (Fin n → F)) :
    (φ.restrict U).IsPositive ↔ φ.IsPositive := by
  classical
  cases φ <;> dsimp only [SubspaceForm.restrict, SubspaceForm.IsPositive] <;>
    (try split_ifs) <;> simp only [iff_self]

private lemma exists_valid_subspaceForm {F : Type*} [Field F] [Fintype F] {n m b : ℕ}
    (hb1 : 1 ≤ b) (hbm : b + 1 ≤ m) (hdot : IsDegreeOneTrivial F m b)
    {f : GrassmannScheme F n b → ℝ} (hf_bool : IsBoolean f) (hf_deg : IsDegreeOne f)
    (V : GrassmannScheme F n m) :
    ∃ φ : SubspaceForm F n, φ.ValidOn V.1 ∧
      ∀ W : GrassmannScheme F n b, W.1 ≤ V.1 → f W = φ.eval W := by
  let e : V.1 ≃ₗ[F] (Fin m → F) :=
    LinearEquiv.ofFinrankEq V.1 (Fin m → F) (V.2.trans (Module.finrank_fin_fun F).symm)
  let fV : GrassmannScheme F m b → ℝ :=
    fun U ↦ restrictToSubspace V.1 f ((subspaceSliceEquiv e b).symm U)
  have hfV_triv : IsTrivial fV :=
    hdot fV (isBoolean_restrictToSubspace e hf_bool) (isDegreeOne_restrictToSubspace e hf_deg)
  let sliceInV : ∀ (W : GrassmannScheme F n b), W.1 ≤ V.1 → GrassmannScheme F m b := fun W hWV ↦
    subspaceSliceEquiv e b ⟨W.1.comap V.1.subtype,
      (Submodule.comapSubtypeEquivOfLe hWV).finrank_eq.trans W.2⟩
  have hpull_back : ∀ W : GrassmannScheme F n b, ∀ hWV : W.1 ≤ V.1,
      f W = fV (sliceInV W hWV) := fun W hWV ↦ by
    dsimp only [fV, sliceInV]
    rw [restrictToSubspace_apply, (subspaceSliceEquiv e b).symm_apply_apply]
    congr 1; apply Subtype.ext; rw [embedSlice_submodule]
    exact ((Submodule.map_comap_subtype V.1 W.1).trans (inf_eq_right.mpr hWV)).symm
  have hpush_le : ∀ (A : Submodule F (Fin m → F)) (W : Submodule F (Fin n → F)), W ≤ V.1 →
      A ≤ (W.comap V.1.subtype).map e.toLinearMap →
      (A.map e.symm.toLinearMap).map V.1.subtype ≤ W := by
    intro A W hWV hle
    have h1 := Submodule.map_mono (f := e.symm.toLinearMap) hle
    have hback : ((W.comap V.1.subtype).map e.toLinearMap).map e.symm.toLinearMap =
        W.comap V.1.subtype := by ext v; simp
    rw [hback] at h1
    have h2 := Submodule.map_mono (f := V.1.subtype) h1
    rwa [Submodule.map_comap_subtype, inf_eq_right.mpr hWV] at h2
  have hpt_map : ∀ q : GrassmannPoint F m, ∃ p : GrassmannPoint F n, p.1 ≤ V.1 ∧
      ∀ W : GrassmannScheme F n b, ∀ hWV : W.1 ≤ V.1,
        xPoint q (sliceInV W hWV) = xPoint p W := by
    intro q; let p : GrassmannPoint F n := embedSlice ((subspaceSliceEquiv e 1).symm q)
    refine ⟨p, embedSlice_le_subspace _, fun W hWV ↦ ?_⟩
    have hiff : q.1 ≤ (sliceInV W hWV).1 ↔ p.1 ≤ W.1 := by
      dsimp only [sliceInV, p]
      rw [subspaceSliceEquiv_submodule, embedSlice_submodule, subspaceSliceEquiv_symm_submodule]
      refine ⟨hpush_le q.1 W.1 hWV, fun hle ↦ ?_⟩
      have hsub : q.1.map e.symm.toLinearMap ≤ W.1.comap V.1.subtype :=
        fun v hv ↦ hle (Submodule.mem_map_of_mem hv)
      have h2 := Submodule.map_mono (f := e.toLinearMap) hsub
      have hfwd : (q.1.map e.symm.toLinearMap).map e.toLinearMap = q.1 := by ext v; simp
      rwa [hfwd] at h2
    by_cases hpW : p.1 ≤ W.1
    · rw [xPoint_of_le (hiff.mpr hpW), xPoint_of_le hpW]
    · rw [xPoint_of_not_le (fun h ↦ hpW (hiff.mp h)), xPoint_of_not_le hpW]
  have hhyp_map : ∀ r : GrassmannPoint F m, ∃ H : Submodule F (Fin n → F),
      H ≤ V.1 ∧ Module.finrank F H + 1 = Module.finrank F V.1 ∧
      ∀ W : GrassmannScheme F n b, ∀ hWV : W.1 ≤ V.1,
        yPoint r (sliceInV W hWV) = hInd H W := by
    intro r; let H_e : Submodule F (Fin m → F) := orthSubmodule r.1
    let H : Submodule F (Fin n → F) := (H_e.map e.symm.toLinearMap).map V.1.subtype
    have hH_dim : Module.finrank F H + 1 = Module.finrank F V.1 := by
      rw [Submodule.finrank_map_subtype_eq, e.symm.finrank_map_eq, finrank_orthSubmodule, r.2, V.2]
      omega
    refine ⟨H, Submodule.map_subtype_le V.1 _, hH_dim, fun W hWV ↦ ?_⟩
    have hiff : (sliceInV W hWV).1 ≤ orthSubmodule r.1 ↔ W.1 ≤ H := by
      dsimp only [sliceInV]; rw [subspaceSliceEquiv_submodule]
      refine ⟨fun hle x hxW ↦ ?_, fun hle ↦ ?_⟩
      · have hxV : x ∈ V.1 := hWV hxW
        have hmem : e ⟨x, hxV⟩ ∈ H_e := hle (Submodule.mem_map_of_mem hxW)
        exact Submodule.mem_map.mpr
          ⟨⟨x, hxV⟩, Submodule.mem_map.mpr ⟨e ⟨x, hxV⟩, hmem, e.symm_apply_apply ⟨x, hxV⟩⟩, rfl⟩
      · have h1 : W.1.comap V.1.subtype ≤ H.comap V.1.subtype := Submodule.comap_mono hle
        have hH_comap : H.comap V.1.subtype = H_e.map e.symm.toLinearMap := by ext v; simp [H]
        rw [hH_comap] at h1
        have h2 := Submodule.map_mono (f := e.toLinearMap) h1
        have hfwd : (H_e.map e.symm.toLinearMap).map e.toLinearMap = H_e := by ext v; simp
        rwa [hfwd] at h2
    by_cases hWH : W.1 ≤ H
    · rw [yPoint_of_le (hiff.mpr hWH), hInd_of_le hWH]
    · rw [yPoint_of_not_le (fun h ↦ hWH (hiff.mp h)), hInd_of_not_le hWH]
  have hxy_not_le : ∀ {p : GrassmannPoint F n} {H : Submodule F (Fin n → F)},
      p.1 ≤ V.1 → H ≤ V.1 → Module.finrank F H + 1 = Module.finrank F V.1 →
      (∀ W : GrassmannScheme F n b, W.1 ≤ V.1 →
        f W = xPoint p W + hInd H W ∨ f W = 1 - xPoint p W - hInd H W) → ¬ p.1 ≤ H := by
    intro p H hpV hHV hH_dim hcomb hpH
    obtain ⟨W', hpW', hW'H⟩ :=
      exists_slice_le_subspace (k := b) hpH (by rw [p.2]; exact hb1) (by have := V.2; omega)
    rcases hcomb W' (hW'H.trans hHV) with h | h <;>
      rw [xPoint_of_le hpW', hInd_of_le hW'H] at h <;>
      rcases hf_bool W' with h0' | h1' <;> linarith
  rcases hfV_triv with h0 | h1 | ⟨q, hxq⟩ | ⟨q, hxq⟩ | ⟨r, hyr⟩ | ⟨r, hyr⟩ |
    ⟨q, r, _, hxy⟩ | ⟨q, r, _, hxy⟩
  · exact ⟨.zero, trivial, fun W hWV ↦ by rw [hpull_back W hWV, h0]; rfl⟩
  · exact ⟨.one, trivial, fun W hWV ↦ by rw [hpull_back W hWV, h1]; rfl⟩
  · obtain ⟨p, hpV, hp_eq⟩ := hpt_map q
    exact ⟨.xPos p, hpV, fun W hWV ↦ by rw [hpull_back W hWV, hxq, hp_eq W hWV]; rfl⟩
  · obtain ⟨p, hpV, hp_eq⟩ := hpt_map q
    exact ⟨.xNeg p, hpV,
      fun W hWV ↦ by rw [hpull_back W hWV, hxq]; dsimp only; rw [hp_eq W hWV]; rfl⟩
  · obtain ⟨H, hHV, hH_dim, hH_eq⟩ := hhyp_map r
    exact ⟨.yPos H, ⟨hHV, hH_dim⟩,
      fun W hWV ↦ by rw [hpull_back W hWV, hyr, hH_eq W hWV]; rfl⟩
  · obtain ⟨H, hHV, hH_dim, hH_eq⟩ := hhyp_map r
    exact ⟨.yNeg H, ⟨hHV, hH_dim⟩,
      fun W hWV ↦ by rw [hpull_back W hWV, hyr]; dsimp only; rw [hH_eq W hWV]; rfl⟩
  · obtain ⟨p, hpV, hp_eq⟩ := hpt_map q; obtain ⟨H, hHV, hH_dim, hH_eq⟩ := hhyp_map r
    refine ⟨.xyPos p H, ⟨hpV, hHV, hH_dim, hxy_not_le hpV hHV hH_dim fun W hWV ↦ Or.inl <| by
      rw [hpull_back W hWV, hxy]; dsimp only; rw [hp_eq W hWV, hH_eq W hWV]⟩,
      fun W hWV ↦ by rw [hpull_back W hWV, hxy]; dsimp only; rw [hp_eq W hWV, hH_eq W hWV]; rfl⟩
  · obtain ⟨p, hpV, hp_eq⟩ := hpt_map q; obtain ⟨H, hHV, hH_dim, hH_eq⟩ := hhyp_map r
    refine ⟨.xyNeg p H, ⟨hpV, hHV, hH_dim, hxy_not_le hpV hHV hH_dim fun W hWV ↦ Or.inr <| by
      rw [hpull_back W hWV, hxy]; dsimp only; rw [hp_eq W hWV, hH_eq W hWV]⟩,
      fun W hWV ↦ by rw [hpull_back W hWV, hxy]; dsimp only; rw [hp_eq W hWV, hH_eq W hWV]; rfl⟩

private lemma SubspaceForm.not_forall_eval_zero {F : Type*} [Field F] {n b : ℕ}
    (hb2 : 2 ≤ b) {U : Submodule F (Fin n → F)} (hbU : b + 1 ≤ Module.finrank F U)
    {φ : SubspaceForm F n} (hφ : φ.ValidOn U) (hne : φ ≠ .zero) :
    ∃ W : GrassmannScheme F n b, W.1 ≤ U ∧ φ.eval W ≠ 0 := by
  cases φ with
  | zero => exact absurd rfl hne
  | one =>
    obtain ⟨W, -, hWU⟩ := exists_slice_le_subspace (k := b)
      (bot_le : (⊥ : Submodule F (Fin n → F)) ≤ U) (by simp) (by omega)
    exact ⟨W, hWU, by simp [SubspaceForm.eval]⟩
  | xPos p =>
    obtain ⟨W, hpW, hWU⟩ := exists_slice_le_subspace (k := b) hφ (by rw [p.2]; omega) (by omega)
    exact ⟨W, hWU, by rw [SubspaceForm.eval, xPoint_of_le hpW]; exact one_ne_zero⟩
  | xNeg p =>
    obtain ⟨u, huU, hup⟩ := IsConcreteLE.not_le_iff_exists.mp fun (hUp : U ≤ p.1) ↦ by
      have hle := Submodule.finrank_mono hUp; rw [p.2] at hle; omega
    have hu0 : u ≠ 0 := fun h0 ↦ hup (h0 ▸ p.1.zero_mem)
    have hqp : spanPoint F u hu0 ≠ p := fun heq ↦ hup (heq ▸ Submodule.mem_span_singleton_self u)
    obtain ⟨W, hWU, _, hpW⟩ := exists_slice_le_point_not_le_point (by omega : 1 ≤ b) hbU hqp
      (span_singleton_le_of_mem huU) hφ
    exact ⟨W, hWU, by rw [SubspaceForm.eval, xPoint_of_not_le hpW]; norm_num⟩
  | yPos H =>
    obtain ⟨W, -, hWH⟩ := exists_slice_le_subspace (k := b)
      (bot_le : (⊥ : Submodule F (Fin n → F)) ≤ H) (by simp) (by have := hφ.2; omega)
    exact ⟨W, hWH.trans hφ.1, by rw [SubspaceForm.eval, hInd_of_le hWH]; exact one_ne_zero⟩
  | yNeg H =>
    obtain ⟨u, huU, huH⟩ := IsConcreteLE.not_le_iff_exists.mp fun (hUH : U ≤ H) ↦ by
      have hle := Submodule.finrank_mono hUH; have := hφ.2; omega
    have hu0 : u ≠ 0 := fun h0 ↦ huH (h0 ▸ H.zero_mem)
    obtain ⟨W, huW, hWU⟩ := exists_slice_le_subspace (k := b) (span_singleton_le_of_mem huU)
      (by rw [finrank_span_singleton hu0]; omega) (by omega)
    have hWH : ¬ W.1 ≤ H := fun hWH ↦ huH (hWH (huW (Submodule.mem_span_singleton_self u)))
    exact ⟨W, hWU, by rw [SubspaceForm.eval, hInd_of_not_le hWH]; norm_num⟩
  | xyPos p H =>
    obtain ⟨W, hpW, hWU⟩ := exists_slice_le_subspace (k := b) hφ.1 (by rw [p.2]; omega) (by omega)
    have hWH : ¬ W.1 ≤ H := fun hWH ↦ hφ.2.2.2 (hpW.trans hWH)
    exact ⟨W, hWU, by rw [SubspaceForm.eval, xPoint_of_le hpW, hInd_of_not_le hWH]; norm_num⟩
  | xyNeg p H =>
    have hUH : 1 ≤ Module.finrank F ↥(U ⊓ H) := by
      rw [inf_eq_right.mpr hφ.2.1]; have := hφ.2.2.1; omega
    obtain ⟨W, hWU, hpW, hWH⟩ :=
      exists_slice_le_not_le_point_not_le_hyperplane hb2 hbU hφ.1 hφ.2.2.2 hUH
    exact ⟨W, hWU, by
      rw [SubspaceForm.eval, xPoint_of_not_le hpW, hInd_of_not_le hWH]; norm_num⟩

private lemma card_slice_le_eq_qBinom {F : Type*} [Field F] [Fintype F] {n b : ℕ}
    (U : Submodule F (Fin n → F))
    [DecidablePred (fun W : GrassmannScheme F n b ↦ W.1 ≤ U)] :
    (Finset.univ.filter (fun W : GrassmannScheme F n b ↦ W.1 ≤ U)).card =
      qBinom (Fintype.card F) (Module.finrank F U) b := by
  have : Finite (Fin n → F) := Module.finite_of_finite F
  let e : {W : GrassmannScheme F n b // W.1 ≤ U} ≃
      {w : Submodule F (Fin n → F) // w ≤ U ∧ Module.finrank F w = b} :=
    { toFun := fun W ↦ ⟨W.1.1, W.2, W.1.2⟩, invFun := fun w ↦ ⟨⟨w.1, w.2.2⟩, w.2.1⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl), right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e,
    Submodule.natCard_le_and_finrank_eq U b, Nat.card_eq_fintype_card]

private lemma card_slice_le_contains_subspace_eq_qBinom {F : Type*} [Field F] [Fintype F] {n b : ℕ}
    {U S : Submodule F (Fin n → F)} (hSU : S ≤ U) (hSb : Module.finrank F S ≤ b)
    [DecidablePred (fun W : GrassmannScheme F n b ↦ W.1 ≤ U ∧ S ≤ W.1)] :
    (Finset.univ.filter (fun W : GrassmannScheme F n b ↦ W.1 ≤ U ∧ S ≤ W.1)).card =
      qBinom (Fintype.card F) (Module.finrank F U - Module.finrank F S)
        (b - Module.finrank F S) := by
  have : Finite (Fin n → F) := Module.finite_of_finite F
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  let SU : Submodule F U := S.comap U.subtype
  have hSU_dim : Module.finrank F SU = Module.finrank F S :=
    (Submodule.comapSubtypeEquivOfLe hSU).finrank_eq
  have hquot_dim : Module.finrank F (U ⧸ SU) = Module.finrank F U - Module.finrank F S := by
    have h := Submodule.finrank_quotient_add_finrank SU; omega
  have hcomap_su : ∀ (W' : Submodule F U), SU ≤ W' →
      Module.finrank F ↥(SU.comap W'.subtype) = Module.finrank F S := fun W' hSW' ↦ by
    rw [← Submodule.finrank_map_subtype_eq W' (SU.comap W'.subtype),
      Submodule.map_comap_subtype, inf_eq_right.mpr hSW', hSU_dim]
  let e : {W : GrassmannScheme F n b // W.1 ≤ U ∧ S ≤ W.1} ≃
      {Q : Submodule F (U ⧸ SU) // Q ≤ ⊤ ∧ Module.finrank F Q = b - Module.finrank F S} :=
    { toFun := fun W ↦
        let W' := W.1.1.comap U.subtype
        have hW'_dim : Module.finrank F W' = b :=
          (Submodule.comapSubtypeEquivOfLe W.2.1).finrank_eq.trans W.1.2
        ⟨W'.map (Submodule.mkQ SU), le_top, by
          have heq := finrank_map_mkQ_add SU W'
          rw [hcomap_su W' (Submodule.comap_mono W.2.2)] at heq; omega⟩
      invFun := fun Q ↦
        let W' := Q.1.comap (Submodule.mkQ SU)
        have hSW' : SU ≤ W' := le_comap_mkQ_of_le le_rfl Q.1
        have hW'_dim : Module.finrank F W' = b := by
          have heq := finrank_map_mkQ_add SU W'
          rw [Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective SU),
            Q.2.2, hcomap_su W' hSW'] at heq; omega
        ⟨⟨W'.map U.subtype, (Submodule.finrank_map_subtype_eq U W').trans hW'_dim⟩,
          Submodule.map_subtype_le U W', by
            rw [((Submodule.map_comap_subtype U S).trans (inf_eq_right.mpr hSU)).symm]
            exact Submodule.map_mono hSW'⟩
      left_inv := fun W ↦ Subtype.ext <| Subtype.ext <| by
        dsimp only; rw [Submodule.comap_map_eq, Submodule.ker_mkQ,
          sup_eq_left.mpr (Submodule.comap_mono W.2.2), Submodule.map_comap_subtype,
          inf_eq_right.mpr W.2.1]
      right_inv := fun Q ↦ Subtype.ext <| by
        dsimp only; ext y; rcases Submodule.mkQ_surjective SU y with ⟨x, rfl⟩
        simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
          Subtype.coe_inj, exists_eq_right]
        exact ⟨fun ⟨x', hx', hxx'⟩ ↦ by
          rwa [show Submodule.mkQ SU x = Submodule.mkQ SU x' from hxx'.symm],
          fun hx ↦ ⟨x, hx, rfl⟩⟩ }
  rw [Nat.card_congr e,
    Submodule.natCard_le_and_finrank_eq (⊤ : Submodule F (U ⧸ SU)) (b - Module.finrank F S),
    finrank_top, hquot_dim, Nat.card_eq_fintype_card]

private lemma SubspaceForm.sum_eval_on {F : Type*} [Field F] [Fintype F] {n b : ℕ}
    (hb1 : 1 ≤ b) {U : Submodule F (Fin n → F)} {φ : SubspaceForm F n} (hφ : φ.ValidOn U)
    [DecidablePred (fun W : GrassmannScheme F n b ↦ W.1 ≤ U)] :
    let q := Fintype.card F; let m := Module.finrank F U
    let A := qBinom q (m - 1) (b - 1); let B := qBinom q (m - 1) b; let T := qBinom q m b
    (∑ W ∈ Finset.univ.filter (fun W : GrassmannScheme F n b ↦ W.1 ≤ U), φ.eval W) =
      match φ with
      | .zero => 0 | .one => (T : ℝ) | .xPos _ => (A : ℝ) | .xNeg _ => (T : ℝ) - (A : ℝ)
      | .yPos _ => (B : ℝ) | .yNeg _ => (T : ℝ) - (B : ℝ)
      | .xyPos _ _ => (A : ℝ) + (B : ℝ) | .xyNeg _ _ => (T : ℝ) - ((A : ℝ) + (B : ℝ)) := by
  classical
  dsimp only
  let S := Finset.univ.filter (fun W : GrassmannScheme F n b ↦ W.1 ≤ U)
  have hS_card : (S.card : ℝ) = ((qBinom (Fintype.card F) (Module.finrank F U) b : ℕ) : ℝ) := by
    exact_mod_cast card_slice_le_eq_qBinom U
  have hx_sum : ∀ p : GrassmannPoint F n, p.1 ≤ U →
      (∑ W ∈ S, xPoint p W) =
        ((qBinom (Fintype.card F) (Module.finrank F U - 1) (b - 1) : ℕ) : ℝ) := fun p hpU ↦ by
    have hsplit : ∑ W ∈ S, xPoint p W = ∑ W ∈ S, if p.1 ≤ W.1 then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun W _ ↦ by by_cases hpW : p.1 ≤ W.1 <;> simp [hpW]
    rw [hsplit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      show S.filter (fun W ↦ p.1 ≤ W.1) =
        Finset.univ.filter (fun W : GrassmannScheme F n b ↦ W.1 ≤ U ∧ p.1 ≤ W.1) by ext W; simp [S]]
    have hc := card_slice_le_contains_subspace_eq_qBinom (b := b) hpU (by rw [p.2]; exact hb1)
    rw [p.2] at hc; exact_mod_cast hc
  have hy_sum : ∀ H : Submodule F (Fin n → F),
      H ≤ U → Module.finrank F H + 1 = Module.finrank F U →
      (∑ W ∈ S, hInd H W) =
        ((qBinom (Fintype.card F) (Module.finrank F U - 1) b : ℕ) : ℝ) := fun H hHU hH_dim ↦ by
    have hsplit : ∑ W ∈ S, hInd H W = ∑ W ∈ S, if W.1 ≤ H then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun W _ ↦ by
        by_cases hWH : W.1 ≤ H <;> simp [hInd_of_le, hInd_of_not_le, hWH]
    have hfilt : S.filter (fun W ↦ W.1 ≤ H) =
        Finset.univ.filter (fun W : GrassmannScheme F n b ↦ W.1 ≤ H) := by
      ext W; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans hHU, h⟩⟩
    rw [hsplit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hfilt]
    have hc := card_slice_le_eq_qBinom (b := b) H
    rw [show Module.finrank F H = Module.finrank F U - 1 by omega] at hc; exact_mod_cast hc
  change (∑ W ∈ S, φ.eval W) = _
  cases φ with
  | zero => simp [SubspaceForm.eval]
  | one => dsimp only [SubspaceForm.eval]; rw [Finset.sum_const, nsmul_eq_mul, mul_one, hS_card]
  | xPos p => exact hx_sum p hφ
  | xNeg p => dsimp only [SubspaceForm.eval]; rw [Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one, hS_card, hx_sum p hφ]
  | yPos H => exact hy_sum H hφ.1 hφ.2
  | yNeg H => dsimp only [SubspaceForm.eval]; rw [Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one, hS_card, hy_sum H hφ.1 hφ.2]
  | xyPos p H => dsimp only [SubspaceForm.eval]; rw [Finset.sum_add_distrib, hx_sum p hφ.1,
      hy_sum H hφ.2.1 hφ.2.2.1]
  | xyNeg p H => dsimp only [SubspaceForm.eval]; rw [Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hS_card, hx_sum p hφ.1,
      hy_sum H hφ.2.1 hφ.2.2.1]; ring

private lemma SubspaceForm.eq_of_eval_eq_on {F : Type*} [Field F] [Finite F] {n b : ℕ}
    (hb2 : 2 ≤ b) {U : Submodule F (Fin n → F)} (hbU : b + 1 ≤ Module.finrank F U)
    {φ₁ φ₂ : SubspaceForm F n} (hφ₁ : φ₁.ValidOn U) (hφ₂ : φ₂.ValidOn U)
    (heq : ∀ W : GrassmannScheme F n b, W.1 ≤ U → φ₁.eval W = φ₂.eval W) :
    φ₁ = φ₂ := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hx_inj : ∀ {p₁ p₂ : GrassmannPoint F n}, p₁.1 ≤ U → p₂.1 ≤ U →
      (∀ W : GrassmannScheme F n b, W.1 ≤ U → xPoint p₁ W = xPoint p₂ W) → p₁ = p₂ := by
    intro p₁ p₂ hp₁U hp₂U hxp; by_contra hne
    obtain ⟨W, hWU, hp₁W, hp₂W⟩ :=
      exists_slice_le_point_not_le_point (by omega : 1 ≤ b) hbU hne hp₁U hp₂U
    have h := hxp W hWU; rw [xPoint_of_le hp₁W, xPoint_of_not_le hp₂W] at h; exact one_ne_zero h
  have hy_inj : ∀ {H₁ H₂ : Submodule F (Fin n → F)},
      H₁ ≤ U → Module.finrank F H₁ + 1 = Module.finrank F U →
      H₂ ≤ U → Module.finrank F H₂ + 1 = Module.finrank F U →
      (∀ W : GrassmannScheme F n b, W.1 ≤ U → hInd H₁ W = hInd H₂ W) → H₁ = H₂ := by
    intro H₁ H₂ hH₁U hH₁_dim hH₂U hH₂_dim hyh; by_contra hne
    obtain ⟨v, hvH₁, hvH₂⟩ := IsConcreteLE.not_le_iff_exists.mp fun hle ↦
      hne (Submodule.eq_of_le_of_finrank_eq hle (by omega))
    have hv0 : v ≠ 0 := fun h0 ↦ hvH₂ (h0 ▸ H₂.zero_mem)
    obtain ⟨W, hvW, hWH₁⟩ := exists_slice_le_subspace (k := b) (span_singleton_le_of_mem hvH₁)
      (by rw [finrank_span_singleton hv0]; omega) (by omega)
    have hWH₂ : ¬ W.1 ≤ H₂ := fun hWH₂ ↦ hvH₂ (hWH₂ (hvW (Submodule.mem_span_singleton_self v)))
    have h := hyh W (hWH₁.trans hH₁U)
    rw [hInd_of_le hWH₁, hInd_of_not_le hWH₂] at h; exact one_ne_zero h
  have hx_ne_y : ∀ {p : GrassmannPoint F n} {H : Submodule F (Fin n → F)},
      p.1 ≤ U → H ≤ U → Module.finrank F H + 1 = Module.finrank F U →
      ¬ ∀ W : GrassmannScheme F n b, W.1 ≤ U → xPoint p W = hInd H W := by
    intro p H hpU hHU hH_dim hxy
    by_cases hpH : p.1 ≤ H
    · obtain ⟨u, huU, huH⟩ := IsConcreteLE.not_le_iff_exists.mp fun (hUH : U ≤ H) ↦ by
        have hle := Submodule.finrank_mono hUH; omega
      have hu0 : u ≠ 0 := fun h0 ↦ huH (h0 ▸ H.zero_mem)
      have hp_ne_u : p.1 ⊓ Submodule.span F {u} = ⊥ :=
        disjoint_iff.mp (Submodule.disjoint_span_singleton_of_notMem fun hu_in ↦ huH (hpH hu_in))
      have hpu_dim : Module.finrank F ↥(p.1 ⊔ Submodule.span F {u}) = 2 := by
        have hg := Submodule.finrank_sup_add_finrank_inf_eq p.1 (Submodule.span F {u})
        rw [hp_ne_u, finrank_bot, p.2, finrank_span_singleton hu0] at hg; omega
      obtain ⟨W, hpuW, hWU⟩ := exists_slice_le_subspace (k := b)
        (sup_le hpU (span_singleton_le_of_mem huU)) (by rw [hpu_dim]; exact hb2) (by omega)
      have hWH : ¬ W.1 ≤ H :=
        fun hle ↦ huH (hle (hpuW (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u))))
      have h := hxy W hWU
      rw [xPoint_of_le (le_sup_left.trans hpuW), hInd_of_not_le hWH] at h; exact one_ne_zero h
    · obtain ⟨W, -, hWH⟩ := exists_slice_le_subspace (k := b)
        (bot_le : (⊥ : Submodule F (Fin n → F)) ≤ H) (by simp) (by omega)
      have h := hxy W (hWH.trans hHU)
      rw [xPoint_of_not_le (fun hpW ↦ hpH (hpW.trans hWH)), hInd_of_le hWH] at h
      exact zero_ne_one h
  have hx_ne_xyNeg : ∀ {p₁ p₂ : GrassmannPoint F n} {H₂ : Submodule F (Fin n → F)},
      p₁.1 ≤ U → p₂.1 ≤ U → H₂ ≤ U → Module.finrank F H₂ + 1 = Module.finrank F U →
      ¬ p₂.1 ≤ H₂ →
      ¬ ∀ W : GrassmannScheme F n b, W.1 ≤ U → xPoint p₁ W = 1 - xPoint p₂ W - hInd H₂ W := by
    intro p₁ p₂ H₂ hp₁U hp₂U hH₂U hH₂_dim hp₂H₂ hsame
    by_cases hp₁H₂ : p₁.1 ≤ H₂
    · obtain ⟨W, hp₁W, hWH₂⟩ :=
        exists_slice_le_subspace (k := b) hp₁H₂ (by rw [p₁.2]; omega) (by omega)
      have h := hsame W (hWH₂.trans hH₂U)
      rw [xPoint_of_le hp₁W, xPoint_of_not_le (fun hp₂W ↦ hp₂H₂ (hp₂W.trans hWH₂)),
        hInd_of_le hWH₂] at h; linarith
    · by_cases hpp : p₁ = p₂
      · subst hpp
        obtain ⟨W, hp₁W, hWU⟩ :=
          exists_slice_le_subspace (k := b) hp₁U (by rw [p₁.2]; omega) (by omega)
        have h := hsame W hWU
        rw [xPoint_of_le hp₁W, hInd_of_not_le (fun hWH₂ ↦ hp₁H₂ (hp₁W.trans hWH₂))] at h; linarith
      · have hsup_le2 : Module.finrank F ↥(p₁.1 ⊔ p₂.1) ≤ 2 := by
          have hg := Submodule.finrank_sup_add_finrank_inf_eq p₁.1 p₂.1
          rw [p₁.2, p₂.2] at hg; omega
        obtain ⟨W, hp₁₂W, hWU⟩ :=
          exists_slice_le_subspace (k := b) (sup_le hp₁U hp₂U) (hsup_le2.trans hb2) (by omega)
        have h := hsame W hWU
        rw [xPoint_of_le (le_sup_left.trans hp₁₂W), xPoint_of_le (le_sup_right.trans hp₁₂W),
          hInd_of_not_le (fun hWH₂ ↦ hp₁H₂ ((le_sup_left.trans hp₁₂W).trans hWH₂))] at h; linarith
  let q := Fintype.card F; let m := Module.finrank F U
  let A := qBinom q (m - 1) (b - 1); let B := qBinom q (m - 1) b; let T := qBinom q m b
  have hq2 : 2 ≤ q := Nat.succ_le_of_lt (Fintype.one_lt_card : 1 < Fintype.card F)
  have hA_R : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast Nat.qBinom_pos q (by omega : b - 1 ≤ m - 1)
  have hB_R : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast Nat.qBinom_pos q (by omega : b ≤ m - 1)
  have hT_eq : T = q ^ b * B + A := by
    obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ b)
    dsimp only [T, A, B]; rw [hm', hb']; simpa [Nat.add_sub_cancel] using qBinom_succ_succ q m' b'
  have hqb_ge : 4 ≤ q ^ b :=
    le_trans (le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_left hq2 2))
      (Nat.pow_le_pow_right (by omega) hb2)
  have hT_R : (T : ℝ) = (q : ℝ) ^ b * (B : ℝ) + (A : ℝ) := by exact_mod_cast hT_eq
  have hqb_R : (4 : ℝ) ≤ (q : ℝ) ^ b := by exact_mod_cast hqb_ge
  have hxyPos_inj : ∀ {p₁ p₂ : GrassmannPoint F n} {H₁ H₂ : Submodule F (Fin n → F)},
      (SubspaceForm.xyPos p₁ H₁).ValidOn U → (SubspaceForm.xyPos p₂ H₂).ValidOn U →
      (∀ W : GrassmannScheme F n b, W.1 ≤ U →
        (SubspaceForm.xyPos p₁ H₁).eval W = (SubspaceForm.xyPos p₂ H₂).eval W) →
      SubspaceForm.xyPos p₁ H₁ = SubspaceForm.xyPos p₂ H₂ := by
    intro p₁ p₂ H₁ H₂ h1 h2 hxy
    have hp_eq : p₁ = p₂ := by
      by_contra hne
      by_cases hp₁H₂ : p₁.1 ≤ H₂
      · let L_all := Finset.univ.filter (fun W : GrassmannScheme F n b ↦ W.1 ≤ U ∧ p₁.1 ≤ W.1)
        let L_H₂ := Finset.univ.filter (fun W : GrassmannScheme F n b ↦ W.1 ≤ H₂ ∧ p₁.1 ≤ W.1)
        let L_p₂ := Finset.univ.filter
          (fun W : GrassmannScheme F n b ↦ W.1 ≤ U ∧ p₁.1 ⊔ p₂.1 ≤ W.1)
        have hsup12_dim : Module.finrank F ↥(p₁.1 ⊔ p₂.1) = 2 := by
          have hg := Submodule.finrank_sup_add_finrank_inf_eq p₁.1 p₂.1
          rw [point_inf_eq_bot_of_ne hne, finrank_bot, p₁.2, p₂.2] at hg; omega
        have hcard_all : L_all.card = qBinom q (m - 1) (b - 1) := by
          have hc := card_slice_le_contains_subspace_eq_qBinom (b := b) h1.1 (by rw [p₁.2]; omega)
          rwa [p₁.2] at hc
        have hcard_H₂ : L_H₂.card = qBinom q (m - 2) (b - 1) := by
          have hc := card_slice_le_contains_subspace_eq_qBinom (b := b) hp₁H₂ (by rw [p₁.2]; omega)
          have hH₂_dim := h2.2.2.1; dsimp only [m]
          rw [p₁.2, show Module.finrank F H₂ - 1 = Module.finrank F U - 2 by omega] at hc; exact hc
        have hcard_p₂ : L_p₂.card = qBinom q (m - 2) (b - 2) := by
          have hc := card_slice_le_contains_subspace_eq_qBinom (b := b)
            (sup_le h1.1 h2.1) (by rw [hsup12_dim]; exact hb2)
          rwa [hsup12_dim] at hc
        have hstrict : qBinom q (m - 2) (b - 1) + qBinom q (m - 2) (b - 2) <
            qBinom q (m - 1) (b - 1) := by
          obtain ⟨m', hm'⟩ : ∃ m', m - 1 = m' + 1 := ⟨m - 2, by omega⟩
          obtain ⟨b', hb'⟩ : ∃ b', b - 1 = b' + 1 := ⟨b - 2, by omega⟩
          rw [hm', hb', show m - 2 = m' by omega, show b - 2 = b' by omega, qBinom_succ_succ]
          have hpos1 : 1 ≤ qBinom q m' (b' + 1) := Nat.qBinom_pos q (by omega)
          have hpow : 2 ≤ q ^ (b' + 1) :=
            le_trans hq2 (by simpa using Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ b' + 1))
          nlinarith
        obtain ⟨W', hW'⟩ : (L_all \ (L_H₂ ∪ L_p₂)).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro hemp
          have hle := (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)).trans
            (Finset.card_union_le L_H₂ L_p₂)
          dsimp only [q, m] at hcard_all hcard_H₂ hcard_p₂ hstrict; omega
        rcases Finset.mem_sdiff.mp hW' with ⟨hW'_all, hW'_not⟩
        rcases Finset.mem_filter.mp hW'_all with ⟨_, hW'U, hp₁W'⟩
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, not_or] at hW'_not
        have h' := hxy W' hW'U
        simp only [SubspaceForm.eval, xPoint_of_le hp₁W',
          hInd_of_not_le (fun hle ↦ h1.2.2.2 (hp₁W'.trans hle)),
          xPoint_of_not_le (fun hp₂W' ↦ hW'_not.2 ⟨Finset.mem_univ _, hW'U, sup_le hp₁W' hp₂W'⟩),
          hInd_of_not_le (fun hle ↦ hW'_not.1 ⟨Finset.mem_univ _, hle, hp₁W'⟩)] at h'; linarith
      · obtain ⟨W, hWU, hp₁W, hp₂W⟩ :=
          exists_slice_le_point_not_le_point (by omega : 1 ≤ b) hbU hne h1.1 h2.1
        have h := hxy W hWU
        simp only [SubspaceForm.eval, xPoint_of_le hp₁W,
          hInd_of_not_le (fun hle ↦ h1.2.2.2 (hp₁W.trans hle)),
          xPoint_of_not_le hp₂W, hInd_of_not_le (fun hle ↦ hp₁H₂ (hp₁W.trans hle))] at h; linarith
    subst hp_eq
    have hH_eq : H₁ = H₂ := hy_inj h1.2.1 h1.2.2.1 h2.2.1 h2.2.2.1 fun W hWU ↦ by
      have h := hxy W hWU; simp only [SubspaceForm.eval] at h; linarith
    subst hH_eq; rfl
  have hneg_neg : ∀ φ : SubspaceForm F n, φ.neg.neg = φ := fun φ ↦ by cases φ <;> rfl
  have hxyPos_ne_xyNeg : ∀ {p₁ p₂ : GrassmannPoint F n} {H₁ H₂ : Submodule F (Fin n → F)},
      (SubspaceForm.xyPos p₁ H₁).ValidOn U → (SubspaceForm.xyNeg p₂ H₂).ValidOn U →
      ¬ ∀ W : GrassmannScheme F n b, W.1 ≤ U →
        (SubspaceForm.xyPos p₁ H₁).eval W = (SubspaceForm.xyNeg p₂ H₂).eval W := by
    intro p₁ p₂ H₁ H₂ h1 h2 hxy
    obtain ⟨W, hpW, hWU⟩ := exists_slice_le_subspace (k := b) (sup_le h1.1 h2.1) (by
      have hg := Submodule.finrank_sup_add_finrank_inf_eq p₁.1 p₂.1; rw [p₁.2, p₂.2] at hg; omega)
      (by omega)
    have h := hxy W hWU
    simp only [SubspaceForm.eval, xPoint_of_le (le_sup_left.trans hpW),
      xPoint_of_le (le_sup_right.trans hpW)] at h
    have h1_nonneg : (0 : ℝ) ≤ hInd H₁ W := by dsimp only [hInd]; split_ifs <;> norm_num
    have h2_nonneg : (0 : ℝ) ≤ hInd H₂ W := by dsimp only [hInd]; split_ifs <;> norm_num
    linarith
  let sumModel : SubspaceForm F n → ℝ
    | .zero => 0 | .one => (T : ℝ) | .xPos _ => (A : ℝ) | .xNeg _ => (T : ℝ) - (A : ℝ)
    | .yPos _ => (B : ℝ) | .yNeg _ => (T : ℝ) - (B : ℝ)
    | .xyPos _ _ => (A : ℝ) + (B : ℝ) | .xyNeg _ _ => (T : ℝ) - ((A : ℝ) + (B : ℝ))
  have hmodel_eq : ∀ {ψ₁ ψ₂ : SubspaceForm F n}, ψ₁.ValidOn U → ψ₂.ValidOn U →
      (∀ W : GrassmannScheme F n b, W.1 ≤ U → ψ₁.eval W = ψ₂.eval W) →
      sumModel ψ₁ = sumModel ψ₂ := by
    intro ψ₁ ψ₂ hv₁ hv₂ heq'
    have hsum := Finset.sum_congr rfl
      (fun (W : GrassmannScheme F n b) (hW : W ∈ Finset.univ.filter (fun W ↦ W.1 ≤ U)) ↦
        heq' W (Finset.mem_filter.mp hW).2)
    rw [SubspaceForm.sum_eval_on (by omega : 1 ≤ b) hv₁,
      SubspaceForm.sum_eval_on (by omega : 1 ≤ b) hv₂] at hsum
    cases ψ₁ <;> cases ψ₂ <;> exact hsum
  have hpos_pos : ∀ {ψ₁ ψ₂ : SubspaceForm F n}, ψ₁.IsPositive → ψ₂.IsPositive →
      ψ₁.ValidOn U → ψ₂.ValidOn U →
      (∀ W : GrassmannScheme F n b, W.1 ≤ U → ψ₁.eval W = ψ₂.eval W) → ψ₁ = ψ₂ := by
    intro ψ₁ ψ₂ hp₁ hp₂ hv₁ hv₂ heq'
    have hsum := hmodel_eq hv₁ hv₂ heq'
    cases ψ₁ <;> cases ψ₂
    all_goals try (unfold SubspaceForm.IsPositive at hp₁ hp₂; contradiction)
    all_goals dsimp only [SubspaceForm.ValidOn, sumModel] at hv₁ hv₂ hsum
    all_goals try (exfalso; linarith only [hA_R, hsum])
    all_goals try (exfalso; nlinarith only [hA_R, hB_R, hT_R, hqb_R, hsum])
    · rfl
    · exact congrArg SubspaceForm.xPos (hx_inj hv₁ hv₂ heq')
    · exact absurd heq' (hx_ne_xyNeg hv₁ hv₂.1 hv₂.2.1 hv₂.2.2.1 hv₂.2.2.2)
    · refine congrArg SubspaceForm.yNeg (hy_inj hv₁.1 hv₁.2 hv₂.1 hv₂.2 fun W hWU ↦ ?_)
      have h := heq' W hWU; simp only [SubspaceForm.eval] at h; linarith
    · exact absurd (fun W hWU ↦ (heq' W hWU).symm)
        (hx_ne_xyNeg hv₂ hv₁.1 hv₁.2.1 hv₁.2.2.1 hv₁.2.2.2)
    · rename_i p₁ H₁ p₂ H₂
      have hpos_eq : (SubspaceForm.xyPos p₁ H₁ : SubspaceForm F n) = .xyPos p₂ H₂ := by
        refine hxyPos_inj hv₁ hv₂ fun W hWU ↦ ?_
        have h := heq' W hWU; simp only [SubspaceForm.eval] at h ⊢; linarith
      cases hpos_eq; rfl
  have hpos_neg : ∀ {ψ₁ ψ₂ : SubspaceForm F n}, ψ₁.IsPositive → ¬ ψ₂.IsPositive →
      ψ₁.ValidOn U → ψ₂.ValidOn U →
      (∀ W : GrassmannScheme F n b, W.1 ≤ U → ψ₁.eval W = ψ₂.eval W) → ψ₁ = ψ₂ := by
    intro ψ₁ ψ₂ hp₁ hp₂ hv₁ hv₂ heq'; exfalso
    have hsum := hmodel_eq hv₁ hv₂ heq'
    cases ψ₁ <;> cases ψ₂
    all_goals try (unfold SubspaceForm.IsPositive at hp₁ hp₂; contradiction)
    all_goals dsimp only [sumModel] at hsum
    all_goals try linarith only [hA_R, hB_R, hsum]
    all_goals try nlinarith only [hA_R, hB_R, hT_R, hqb_R, hsum]
    · rename_i p₁ p₂
      have hsup_dim : Module.finrank F ↥(p₁.1 ⊔ p₂.1) ≤ b := by
        have hg := Submodule.finrank_sup_add_finrank_inf_eq p₁.1 p₂.1; rw [p₁.2, p₂.2] at hg; omega
      obtain ⟨W, hpW, hWU⟩ := exists_slice_le_subspace (k := b) (sup_le hv₁ hv₂) hsup_dim (by omega)
      have h := heq' W hWU
      simp only [SubspaceForm.eval, xPoint_of_le (le_sup_left.trans hpW),
        xPoint_of_le (le_sup_right.trans hpW)] at h; linarith
    · exact hx_ne_y hv₁ hv₂.1 hv₂.2 heq'
    · refine hx_ne_y hv₂ hv₁.1 hv₁.2 fun W hWU ↦ ?_
      have h := heq' W hWU; simp only [SubspaceForm.eval] at h; linarith
    · exact hxyPos_ne_xyNeg hv₂ hv₁ fun W hWU ↦ (heq' W hWU).symm
  by_cases hp₁ : φ₁.IsPositive <;> by_cases hp₂ : φ₂.IsPositive
  · exact hpos_pos hp₁ hp₂ hφ₁ hφ₂ heq
  · exact hpos_neg hp₁ hp₂ hφ₁ hφ₂ heq
  · exact (hpos_neg hp₂ hp₁ hφ₂ hφ₁ fun W hWU ↦ (heq W hWU).symm).symm
  · have hneg_eq : φ₁.neg = φ₂.neg :=
      hpos_pos ((φ₁.neg_isPositive).mpr hp₁) ((φ₂.neg_isPositive).mpr hp₂)
        ((φ₁.neg_validOn U).mpr hφ₁) ((φ₂.neg_validOn U).mpr hφ₂) fun W hWU ↦ by
        rw [SubspaceForm.neg_eval, SubspaceForm.neg_eval, heq W hWU]
    rw [← hneg_neg φ₁, ← hneg_neg φ₂, hneg_eq]

end SubspaceTrivialForms

/-! ### 3. Grassmann Graph Propagation and Single-Step Restriction -/

section GraphPropagation

private lemma exists_walk_contains_point {F : Type*} [Field F] {n k : ℕ}
    (hk2 : 2 ≤ k) (_hkn : k ≤ n) (p : GrassmannPoint F n)
    {V₁ V₂ : GrassmannScheme F n k} (hp₁ : p.1 ≤ V₁.1) (hp₂ : p.1 ≤ V₂.1) :
    ∃ w : (SimpleGraph.grassmannGraph F (Fin n → F) k).Walk V₁ V₂,
      ∀ X ∈ w.support, p.1 ≤ X.1 := by
  have hcomap_p : ∀ S : Submodule F (Fin n → F), p.1 ≤ S →
      Module.finrank F ↥(p.1.comap S.subtype) = 1 := fun S hpS ↦ by
    rw [← Submodule.finrank_map_subtype_eq S (p.1.comap S.subtype),
      Submodule.map_comap_subtype, inf_eq_right.mpr hpS, p.2]
  let proj : ∀ V : GrassmannScheme F n k, p.1 ≤ V.1 →
      Grassmann.Slice F ((Fin n → F) ⧸ p.1) (k - 1) := fun V hpV ↦
    ⟨V.1.map (Submodule.mkQ p.1), by
      have heq := finrank_map_mkQ_add p.1 V.1; rw [V.2, hcomap_p V.1 hpV] at heq; omega⟩
  let lift : Grassmann.Slice F ((Fin n → F) ⧸ p.1) (k - 1) → GrassmannScheme F n k := fun Q ↦
    ⟨Q.1.comap (Submodule.mkQ p.1), by
      have heq := finrank_map_mkQ_add p.1 (Q.1.comap (Submodule.mkQ p.1))
      rw [Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective p.1),
        Q.2, hcomap_p _ (le_comap_mkQ_of_le le_rfl Q.1)] at heq; omega⟩
  have hlift_proj : ∀ (V : GrassmannScheme F n k) (hpV : p.1 ≤ V.1), lift (proj V hpV) = V :=
    fun V hpV ↦ Subtype.ext <| by
      dsimp only [lift, proj]; rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hpV]
  have hlift_adj : ∀ {Q₁ Q₂ : Grassmann.Slice F ((Fin n → F) ⧸ p.1) (k - 1)},
      (SimpleGraph.grassmannGraph F ((Fin n → F) ⧸ p.1) (k - 1)).Adj Q₁ Q₂ →
      (SimpleGraph.grassmannGraph F (Fin n → F) k).Adj (lift Q₁) (lift Q₂) := by
    intro Q₁ Q₂ hadj; rw [SimpleGraph.grassmannGraph_adj] at hadj ⊢
    dsimp only [lift]; rw [← Submodule.comap_inf]
    have heq := finrank_map_mkQ_add p.1 ((Q₁.1 ⊓ Q₂.1).comap (Submodule.mkQ p.1))
    rw [Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective p.1),
      hcomap_p _ (le_comap_mkQ_of_le le_rfl (Q₁.1 ⊓ Q₂.1))] at heq; omega
  obtain ⟨wQ⟩ := SimpleGraph.preconnected_grassmannGraph F ((Fin n → F) ⧸ p.1) (k - 1)
    (proj V₁ hp₁) (proj V₂ hp₂)
  have hlift_walk : ∀ {Q₁ Q₂ : Grassmann.Slice F ((Fin n → F) ⧸ p.1) (k - 1)},
      (SimpleGraph.grassmannGraph F ((Fin n → F) ⧸ p.1) (k - 1)).Walk Q₁ Q₂ →
      ∃ w : (SimpleGraph.grassmannGraph F (Fin n → F) k).Walk (lift Q₁) (lift Q₂),
        ∀ X ∈ w.support, p.1 ≤ X.1 := by
    intro Q₁ Q₂ w; induction w with
    | nil =>
      refine ⟨.nil, fun X hX ↦ ?_⟩
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hX
      rw [hX]; exact le_comap_mkQ_of_le le_rfl _
    | @cons Qₐ _ _ hadj _ ih =>
      obtain ⟨w', hw'⟩ := ih
      refine ⟨.cons (hlift_adj hadj) w', fun X hX ↦ ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hX
      rcases hX with rfl | hX'
      · exact le_comap_mkQ_of_le le_rfl Qₐ.1
      · exact hw' X hX'
  obtain ⟨w, hw⟩ := hlift_walk wQ
  exact ⟨w.copy (hlift_proj V₁ hp₁) (hlift_proj V₂ hp₂),
    fun X hX ↦ hw X (SimpleGraph.Walk.support_copy _ _ _ ▸ hX)⟩

private lemma walk_prop_of_adj_le_subspace {F : Type*} [Field F] {n k : ℕ}
    {P : GrassmannScheme F n k → Prop} {V₁ V₂ : GrassmannScheme F n k}
    (w : (SimpleGraph.grassmannGraph F (Fin n → F) k).Walk V₁ V₂)
    (hw : ∀ X ∈ w.support, P X) {Q : GrassmannScheme F n k → Prop}
    (hstep : ∀ {Z Z' : GrassmannScheme F n k},
      (SimpleGraph.grassmannGraph F (Fin n → F) k).Adj Z Z' → P Z → P Z' → Q Z → Q Z')
    (hQ₁ : Q V₁) : Q V₂ := by
  induction w with
  | nil => exact hQ₁
  | @cons X Y _ hadj _ ih =>
    exact ih (fun U hU ↦ hw U (by simp [hU])) (hstep hadj (hw X (by simp)) (hw Y (by simp)) hQ₁)

private lemma extend_hyperplane_step {F : Type*} [Field F] {n b : ℕ}
    (hb2 : 2 ≤ b) (hbn : b + 2 ≤ n)
    {f : GrassmannScheme F (n + 1) b → ℝ}
    {Good : GrassmannScheme F (n + 1) n → Submodule F (Fin (n + 1) → F) → Prop}
    {V₀ : GrassmannScheme F (n + 1) n} {H₀ : Submodule F (Fin (n + 1) → F)}
    {u₀ : Fin (n + 1) → F}
    (hH₀V₀ : H₀ ≤ V₀.1) (hH₀_dim : Module.finrank F H₀ + 1 = n)
    (hu₀V₀ : u₀ ∈ V₀.1) (hu₀H₀ : u₀ ∉ H₀) (hGood₀ : Good V₀ H₀)
    (hGood_ex : ∀ V : GrassmannScheme F (n + 1) n, u₀ ∈ V.1 →
      ∃ H : Submodule F (Fin (n + 1) → F),
        H ≤ V.1 ∧ Module.finrank F H + 1 = n ∧ u₀ ∉ H ∧ Good V H)
    (hGood_zero : ∀ {V : GrassmannScheme F (n + 1) n} {H : Submodule F (Fin (n + 1) → F)},
      Good V H → ∀ W : GrassmannScheme F (n + 1) b, W.1 ≤ V.1 → W.1 ≤ H → f W = 0)
    (hGood_one : ∀ {V : GrassmannScheme F (n + 1) n} {H : Submodule F (Fin (n + 1) → F)},
      Good V H → ∀ W : GrassmannScheme F (n + 1) b, W.1 ≤ V.1 → ¬ W.1 ≤ H →
      ¬ Submodule.span F {u₀} ≤ W.1 → f W = 1) :
    ∃ r₀ : GrassmannPoint F (n + 1),
      ¬ u₀ ∈ orthSubmodule r₀.1 ∧
      (∀ W : GrassmannScheme F (n + 1) b, W.1 ≤ orthSubmodule r₀.1 → f W = 0) ∧
      (∀ (V : GrassmannScheme F (n + 1) n) (H : Submodule F (Fin (n + 1) → F)),
        u₀ ∈ V.1 → H ≤ V.1 → Module.finrank F H + 1 = n → Good V H →
        H = V.1 ⊓ orthSubmodule r₀.1) := by
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl V₀.1
  have hgrassK := Submodule.finrank_sup_add_finrank_inf_eq V₀.1 K
  rw [hK.sup_eq_top, hK.inf_eq_bot, finrank_top, finrank_bot,
    Module.finrank_fin_fun, V₀.2] at hgrassK
  obtain ⟨k₀, hk₀K, hk₀0⟩ := exists_mem_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank F K)
  have hk₀V₀ : k₀ ∉ V₀.1 := fun hk₀V₀ ↦ hk₀0 <| by
    have hmem : k₀ ∈ V₀.1 ⊓ K := ⟨hk₀V₀, hk₀K⟩
    rwa [disjoint_iff.mp hK.disjoint, Submodule.mem_bot] at hmem
  obtain ⟨K₀, hK₀H₀, hK₀_dim⟩ :=
    Submodule.exists_le_and_finrank_eq H₀ (by omega : n - 2 ≤ Module.finrank F H₀)
  have hu₀K₀ : u₀ ∉ K₀ := fun h ↦ hu₀H₀ (hK₀H₀ h)
  let K₀u := K₀ ⊔ Submodule.span F {u₀}
  have hK₀u_dim : Module.finrank F K₀u = n - 1 := by
    rw [Submodule.finrank_sup_span_singleton hu₀K₀, hK₀_dim]; omega
  have hk₀_K₀u : k₀ ∉ K₀u := fun h ↦
    hk₀V₀ ((sup_le (hK₀H₀.trans hH₀V₀) (span_singleton_le_of_mem hu₀V₀)) h)
  let Vk : GrassmannScheme F (n + 1) n := ⟨K₀u ⊔ Submodule.span F {k₀}, by
    rw [Submodule.finrank_sup_span_singleton hk₀_K₀u, hK₀u_dim]; omega⟩
  have hu₀Vk : u₀ ∈ Vk.1 :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u₀))
  obtain ⟨Hk, hHkVk, hHk_dim, hu₀Hk, hGood_k⟩ := hGood_ex Vk hu₀Vk
  have hnot_span : ∀ {S : Submodule F (Fin (n + 1) → F)}, u₀ ∉ S → ¬ Submodule.span F {u₀} ≤ S :=
    fun hu hle ↦ hu (hle (Submodule.mem_span_singleton_self u₀))
  have hW_le_H_of_zero : ∀ {V : GrassmannScheme F (n + 1) n} {H : Submodule F (Fin (n + 1) → F)},
      Good V H → ∀ W : GrassmannScheme F (n + 1) b, W.1 ≤ V.1 → f W = 0 →
      ¬ Submodule.span F {u₀} ≤ W.1 → W.1 ≤ H := fun hGV W hWV hf0 hu₀W ↦ by
    by_contra hnot; have hf1 := hGood_one hGV W hWV hnot hu₀W; linarith
  have hex_V_u₀ : ∀ S : Submodule F (Fin (n + 1) → F), Module.finrank F S ≤ n → u₀ ∈ S →
      ∃ (V : GrassmannScheme F (n + 1) n) (H : Submodule F (Fin (n + 1) → F)),
        S ≤ V.1 ∧ H ≤ V.1 ∧ Module.finrank F H + 1 = n ∧ u₀ ∉ H ∧ Good V H := fun S hS hu₀S ↦ by
    obtain ⟨V, hSV, -⟩ := exists_slice_le_subspace (k := n) (le_top : S ≤ ⊤) hS
      (by rw [finrank_top, Module.finrank_fin_fun]; omega)
    obtain ⟨H, hHV, hH_dim, hu₀H, hGood⟩ := hGood_ex V (hSV hu₀S)
    exact ⟨V, H, hSV, hHV, hH_dim, hu₀H, hGood⟩
  have hK₀Hk : K₀ ≤ Hk := fun x hxK₀ ↦ by
    by_contra hxHk
    have hx0 : x ≠ 0 := fun h0 ↦ hxHk (h0 ▸ Hk.zero_mem)
    obtain ⟨W, hxW, hWK₀⟩ := exists_slice_le_subspace (k := b) (span_singleton_le_of_mem hxK₀)
      (by rw [finrank_span_singleton hx0]; omega) (by omega)
    exact hxHk (hW_le_H_of_zero hGood_k W ((hWK₀.trans le_sup_left).trans le_sup_left)
      (hGood_zero hGood₀ W ((hWK₀.trans hK₀H₀).trans hH₀V₀) (hWK₀.trans hK₀H₀))
      (hnot_span fun h ↦ hu₀K₀ (hWK₀ h)) (hxW (Submodule.mem_span_singleton_self x)))
  obtain ⟨w_gen, hw_Hk, hw_K₀⟩ := IsConcreteLE.not_le_iff_exists.mp fun (hle : Hk ≤ K₀) ↦ by
    have hd := Submodule.finrank_mono hle; omega
  rcases Submodule.mem_sup.mp (hHkVk hw_Hk) with ⟨y, hyK₀u, z, hz_k, hyz⟩
  rcases Submodule.mem_sup.mp hyK₀u with ⟨x₀, hx₀K₀, u_part, hu_part, hxu⟩
  rw [Submodule.mem_span_singleton] at hz_k hu_part
  obtain ⟨β, rfl⟩ := hz_k; obtain ⟨α, rfl⟩ := hu_part
  have hβ0 : β ≠ 0 := by
    intro hβ0; rw [hβ0, zero_smul, add_zero] at hyz; subst hyz; subst hxu
    have hαu_Hk : α • u₀ ∈ Hk := by simpa using Hk.sub_mem hw_Hk (hK₀Hk hx₀K₀)
    have hα0 : α = 0 := by
      by_contra hα0; exact hu₀Hk (by simpa [inv_smul_smul₀ hα0] using Hk.smul_mem α⁻¹ hαu_Hk)
    rw [hα0, zero_smul, add_zero] at hw_K₀; exact hw_K₀ hx₀K₀
  let c₀ : F := β⁻¹ * α; let z₀ : Fin (n + 1) → F := k₀ + c₀ • u₀
  have hz₀Hk : z₀ ∈ Hk := by
    have hvec : z₀ = β⁻¹ • (w_gen - x₀) := by
      rw [← hyz, ← hxu]; dsimp only [z₀, c₀]
      rw [add_assoc, add_sub_cancel_left, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hβ0,
        one_smul]; exact add_comm k₀ _
    rw [hvec]; exact Hk.smul_mem β⁻¹ (Hk.sub_mem hw_Hk (hK₀Hk hx₀K₀))
  have hz₀V₀ : z₀ ∉ V₀.1 := fun hz₀V₀ ↦ hk₀V₀ <| by
    simpa [z₀] using V₀.1.sub_mem hz₀V₀ (V₀.1.smul_mem c₀ hu₀V₀)
  have hz₀H₀ : z₀ ∉ H₀ := fun h ↦ hz₀V₀ (hH₀V₀ h)
  let Hstar : Submodule F (Fin (n + 1) → F) := H₀ ⊔ Submodule.span F {z₀}
  have hHstar_dim : Module.finrank F Hstar = n := by
    rw [Submodule.finrank_sup_span_singleton hz₀H₀, hH₀_dim]
  have hu₀_not_sup_z₀ : ∀ {S : Submodule F (Fin (n + 1) → F)},
      S ≤ H₀ → ¬ Submodule.span F {u₀} ≤ S ⊔ Submodule.span F {z₀} := fun {S} hSH₀ hle ↦ by
    rcases Submodule.mem_sup.mp (hle (Submodule.mem_span_singleton_self u₀)) with
      ⟨a, haS, c, hcz, hac⟩
    rw [Submodule.mem_span_singleton] at hcz; obtain ⟨δ, rfl⟩ := hcz
    have hδ0 : δ = 0 := by
      by_contra hδ0
      have hz₀_in : δ • z₀ ∈ V₀.1 := by
        rw [← (eq_sub_of_add_eq' hac).symm]; exact V₀.1.sub_mem hu₀V₀ (hH₀V₀ (hSH₀ haS))
      exact hz₀V₀ (by simpa [inv_smul_smul₀ hδ0] using V₀.1.smul_mem δ⁻¹ hz₀_in)
    rw [hδ0, zero_smul, add_zero] at hac; subst hac; exact hu₀H₀ (hSH₀ haS)
  have hu₀Hstar : u₀ ∉ Hstar := fun h ↦ hu₀_not_sup_z₀ le_rfl (span_singleton_le_of_mem h)
  have hfinrank_sup_pt_le : ∀ (S : Submodule F (Fin (n + 1) → F)) (v : Fin (n + 1) → F),
      Module.finrank F ↥(S ⊔ Submodule.span F {v}) ≤ Module.finrank F S + 1 := fun S v ↦ by
    by_cases hv : v ∈ S
    · have hm := Submodule.finrank_mono (sup_eq_left.mpr (span_singleton_le_of_mem hv)).le; omega
    · rw [Submodule.finrank_sup_span_singleton hv]
  obtain ⟨r₀, hr₀⟩ := exists_point_orthSubmodule_eq_of_finrank_eq_pred
    (by omega : Module.finrank F Hstar = (n + 1) - 1) (by omega : 1 ≤ n + 1)
  have hf_zero_Hstar : ∀ W : GrassmannScheme F (n + 1) b, W.1 ≤ Hstar → f W = 0 := by
    intro W hWHstar
    by_cases hWH₀ : W.1 ≤ H₀
    · exact hGood_zero hGood₀ W (hWH₀.trans hH₀V₀) hWH₀
    · let W₀ : Submodule F (Fin (n + 1) → F) := W.1 ⊓ H₀
      have hW₀_dim : Module.finrank F W₀ + 1 = b := by
        have hsup_eq : W.1 ⊔ H₀ = Hstar := Submodule.eq_of_le_of_finrank_eq
          (sup_le hWHstar le_sup_left) (by
            have hlt := Submodule.finrank_lt_finrank_of_lt
              (lt_of_le_of_ne (le_sup_right : H₀ ≤ W.1 ⊔ H₀) fun h ↦ hWH₀ (h ▸ le_sup_left))
            have hle := (Submodule.finrank_mono (sup_le hWHstar le_sup_left)).trans_eq hHstar_dim
            omega)
        have hg := Submodule.finrank_sup_add_finrank_inf_eq W.1 H₀
        rw [hsup_eq, hHstar_dim, W.2] at hg; dsimp only [W₀]; omega
      obtain ⟨w, hwW, hwH₀⟩ := IsConcreteLE.not_le_iff_exists.mp hWH₀
      rcases Submodule.mem_sup.mp (hWHstar hwW) with ⟨h_part, hh_part, z_part, hz_part, hhz⟩
      rw [Submodule.mem_span_singleton] at hz_part; obtain ⟨γ, rfl⟩ := hz_part
      have hγ0 : γ ≠ 0 := fun hγ0 ↦ hwH₀ <| by rw [← hhz, hγ0, zero_smul, add_zero]; exact hh_part
      let h₁ : Fin (n + 1) → F := γ⁻¹ • h_part
      have hh₁H₀ : h₁ ∈ H₀ := H₀.smul_mem γ⁻¹ hh_part
      let w' : Fin (n + 1) → F := h₁ + z₀
      have hw'W : w' ∈ W.1 := by
        have hvec : w' = γ⁻¹ • w := by
          dsimp only [w', h₁]; rw [← hhz, smul_add, smul_smul, inv_mul_cancel₀ hγ0, one_smul]
        rw [hvec]; exact W.1.smul_mem γ⁻¹ hwW
      have hw'H₀ : w' ∉ H₀ := fun hw'H₀ ↦ hz₀H₀ <| by simpa [w'] using H₀.sub_mem hw'H₀ hh₁H₀
      have hW_eq : W.1 = W₀ ⊔ Submodule.span F {w'} := (Submodule.eq_of_le_of_finrank_eq
        (sup_le (inf_le_left : W₀ ≤ W.1) (span_singleton_le_of_mem hw'W))
        (by rw [Submodule.finrank_sup_span_singleton (fun (h : w' ∈ W₀) ↦ hw'H₀ h.2),
          hW₀_dim, W.2])).symm
      have hW₀K₀_dim : b - 2 ≤ Module.finrank F ↥(W₀ ⊓ K₀) := by
        have hsup_le : Module.finrank F ↥(W₀ ⊔ K₀) ≤ n - 1 :=
          (Submodule.finrank_mono (sup_le inf_le_right hK₀H₀)).trans_eq (by omega)
        have hg := Submodule.finrank_sup_add_finrank_inf_eq W₀ K₀; omega
      obtain ⟨A', hW₀K₀_A', hA'K₀⟩ := exists_slice_le_subspace (k := b - 1)
        (inf_le_right : W₀ ⊓ K₀ ≤ K₀)
        ((Submodule.finrank_mono (inf_le_left : W₀ ⊓ K₀ ≤ W₀)).trans_eq (by omega))
        (by omega : b - 1 ≤ Module.finrank F K₀)
      have hW₀A'_dim : Module.finrank F ↥(W₀ ⊔ A'.1) ≤ b := by
        have hle_inf := Submodule.finrank_mono (le_inf (inf_le_left : W₀ ⊓ K₀ ≤ W₀) hW₀K₀_A')
        have hg := Submodule.finrank_sup_add_finrank_inf_eq W₀ A'.1; rw [A'.2] at hg; omega
      let Wz : GrassmannScheme F (n + 1) b := ⟨W₀ ⊔ Submodule.span F {z₀}, by
        rw [Submodule.finrank_sup_span_singleton (fun (h : z₀ ∈ W₀) ↦ hz₀H₀ h.2), hW₀_dim]⟩
      have hf_Wz : f Wz = 0 := by
        let U₁ := (W₀ ⊔ A'.1) ⊔ Submodule.span F {u₀} ⊔ Submodule.span F {z₀}
        have hU₁_dim : Module.finrank F U₁ ≤ n := by
          have h1 := hfinrank_sup_pt_le (W₀ ⊔ A'.1) u₀
          have h2 := hfinrank_sup_pt_le ((W₀ ⊔ A'.1) ⊔ Submodule.span F {u₀}) z₀
          dsimp only [U₁]; omega
        obtain ⟨V₁, H₁, hU₁V₁, hH₁V₁, -, -, hGood₁⟩ := hex_V_u₀ U₁ hU₁_dim
          (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u₀)))
        have hz₀_not_A' : z₀ ∉ A'.1 := fun hz₀A' ↦ hz₀H₀ (hK₀H₀ (hA'K₀ hz₀A'))
        let Az : GrassmannScheme F (n + 1) b := ⟨A'.1 ⊔ Submodule.span F {z₀}, by
          rw [Submodule.finrank_sup_span_singleton hz₀_not_A', A'.2]; omega⟩
        have hAz_H₁ : Az.1 ≤ H₁ := hW_le_H_of_zero hGood₁ Az
          (sup_le ((le_sup_right.trans le_sup_left).trans le_sup_left |>.trans hU₁V₁)
            (le_sup_right.trans hU₁V₁))
          (hGood_zero hGood_k Az
            (sup_le ((hA'K₀.trans le_sup_left).trans le_sup_left)
              (span_singleton_le_of_mem (hHkVk hz₀Hk)))
            (sup_le (hA'K₀.trans hK₀Hk) (span_singleton_le_of_mem hz₀Hk)))
          (hu₀_not_sup_z₀ (hA'K₀.trans hK₀H₀))
        have hW₀_H₁ : W₀ ≤ H₁ := by
          obtain ⟨B₀, hWA'B₀, hB₀H₀⟩ := exists_slice_le_subspace (k := b)
            (sup_le inf_le_right (hA'K₀.trans hK₀H₀)) hW₀A'_dim (by omega)
          have hge : b - 1 ≤ Module.finrank F ↥(W₀ ⊔ A'.1) := by
            have hA' := A'.2; have hm := Submodule.finrank_mono (le_sup_right : A'.1 ≤ W₀ ⊔ A'.1)
            omega
          rcases Nat.eq_or_lt_of_le hW₀A'_dim with heq | hlt
          · have heq' : W₀ ⊔ A'.1 = B₀.1 :=
              Submodule.eq_of_le_of_finrank_eq hWA'B₀ (heq.trans B₀.2.symm)
            exact le_sup_left.trans (heq' ▸ hW_le_H_of_zero hGood₁ B₀
              (heq' ▸ (le_sup_left.trans le_sup_left |>.trans hU₁V₁))
              (hGood_zero hGood₀ B₀ (hB₀H₀.trans hH₀V₀) hB₀H₀)
              (hnot_span fun h ↦ hu₀H₀ (hB₀H₀ h)))
          · have hA'_eq : A'.1 = W₀ ⊔ A'.1 :=
              Submodule.eq_of_le_of_finrank_eq le_sup_right (by omega)
            exact le_sup_left.trans (hA'_eq ▸ (le_sup_left.trans hAz_H₁))
        have hWz_H₁ : Wz.1 ≤ H₁ := sup_le hW₀_H₁ (le_sup_right.trans hAz_H₁)
        exact hGood_zero hGood₁ Wz (hWz_H₁.trans hH₁V₁) hWz_H₁
      let U₂ := W₀ ⊔ Submodule.span F {u₀} ⊔ Submodule.span F {h₁} ⊔ Submodule.span F {z₀}
      have hU₂_dim : Module.finrank F U₂ ≤ n := by
        have h1 := hfinrank_sup_pt_le W₀ u₀
        have h2 := hfinrank_sup_pt_le (W₀ ⊔ Submodule.span F {u₀}) h₁
        have h3 := hfinrank_sup_pt_le (W₀ ⊔ Submodule.span F {u₀} ⊔ Submodule.span F {h₁}) z₀
        dsimp only [U₂]; omega
      obtain ⟨V₂, H₂, hU₂V₂, hH₂V₂, -, -, hGood₂⟩ := hex_V_u₀ U₂ hU₂_dim (Submodule.mem_sup_left
        (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u₀))))
      have hWz_H₂ : Wz.1 ≤ H₂ := hW_le_H_of_zero hGood₂ Wz
        (sup_le (((le_sup_left.trans le_sup_left).trans le_sup_left).trans hU₂V₂)
          (le_sup_right.trans hU₂V₂)) hf_Wz (hu₀_not_sup_z₀ inf_le_right)
      have hh₁_H₂ : h₁ ∈ H₂ := by
        by_cases hh₁W₀ : h₁ ∈ W₀
        · exact (le_sup_left.trans hWz_H₂) hh₁W₀
        · let Wh : GrassmannScheme F (n + 1) b := ⟨W₀ ⊔ Submodule.span F {h₁}, by
            rw [Submodule.finrank_sup_span_singleton hh₁W₀, hW₀_dim]⟩
          have hWhH₀ : Wh.1 ≤ H₀ := sup_le inf_le_right (span_singleton_le_of_mem hh₁H₀)
          exact hW_le_H_of_zero hGood₂ Wh
            (sup_le (((le_sup_left.trans le_sup_left).trans le_sup_left).trans hU₂V₂)
              ((le_sup_right.trans le_sup_left).trans hU₂V₂))
            (hGood_zero hGood₀ Wh (hWhH₀.trans hH₀V₀) hWhH₀)
            (hnot_span fun h ↦ hu₀H₀ (hWhH₀ h))
            (Submodule.mem_sup_right (Submodule.mem_span_singleton_self h₁))
      have hw'_H₂ : w' ∈ H₂ :=
        H₂.add_mem hh₁_H₂ ((le_sup_right.trans hWz_H₂) (Submodule.mem_span_singleton_self z₀))
      have hW_H₂ : W.1 ≤ H₂ := by
        rw [hW_eq]; exact sup_le (le_sup_left.trans hWz_H₂) (span_singleton_le_of_mem hw'_H₂)
      exact hGood_zero hGood₂ W (hW_H₂.trans hH₂V₂) hW_H₂
  refine ⟨r₀, hr₀ ▸ hu₀Hstar, fun W hW ↦ hf_zero_Hstar W (hr₀ ▸ hW),
    fun V H hu₀V hHV hH_dim hGoodV ↦ ?_⟩
  rw [hr₀]
  have hVH_dim := finrank_inter_codim_one_of_not_le (n := n + 1)
    (by omega : Module.finrank F Hstar + 1 = n + 1) (fun hV ↦ hu₀Hstar (hV hu₀V))
  rw [V.2] at hVH_dim
  refine (Submodule.eq_of_le_of_finrank_eq (fun x hx ↦ ?_) (by omega)).symm
  by_contra hxH
  have hx0 : x ≠ 0 := fun h0 ↦ hxH (h0 ▸ H.zero_mem)
  obtain ⟨W, hxW, hWVH⟩ := exists_slice_le_subspace (k := b) (span_singleton_le_of_mem hx)
    (by rw [finrank_span_singleton hx0]; omega) (by omega)
  exact hxH (hW_le_H_of_zero hGoodV W (hWVH.trans inf_le_left)
    (hf_zero_Hstar W (hWVH.trans inf_le_right))
    (hnot_span fun h ↦ hu₀Hstar ((hWVH.trans inf_le_right) h))
    (hxW (Submodule.mem_span_singleton_self x)))

private lemma dot_step_succ {F : Type*} [Field F] [Fintype F] {n b : ℕ}
    (hb2 : 2 ≤ b) (hbn : b + 2 ≤ n) (hdot : IsDegreeOneTrivial F n b) :
    IsDegreeOneTrivial F (n + 1) b := by
  classical
  let mkForm : ∀ {g : GrassmannScheme F (n + 1) b → ℝ}, IsBoolean g → IsDegreeOne g →
      GrassmannScheme F (n + 1) n → SubspaceForm F (n + 1) :=
    fun hg_bool hg_deg V ↦
      Classical.choose (exists_valid_subspaceForm (by omega : 1 ≤ b) (by omega : b + 1 ≤ n)
        hdot hg_bool hg_deg V)
  have mkForm_spec : ∀ {g : GrassmannScheme F (n + 1) b → ℝ}
      (hg_bool : IsBoolean g) (hg_deg : IsDegreeOne g) (V : GrassmannScheme F (n + 1) n),
      (mkForm hg_bool hg_deg V).ValidOn V.1 ∧
        ∀ W : GrassmannScheme F (n + 1) b, W.1 ≤ V.1 → g W = (mkForm hg_bool hg_deg V).eval W :=
    fun hg_bool hg_deg V ↦ Classical.choose_spec
      (exists_valid_subspaceForm (by omega : 1 ≤ b) (by omega : b + 1 ≤ n) hdot hg_bool hg_deg V)
  have hex_slice_sup : ∀ S : Submodule F (Fin (n + 1) → F), Module.finrank F S ≤ n →
      ∃ V : GrassmannScheme F (n + 1) n, S ≤ V.1 := fun S hS ↦ by
    obtain ⟨V, hSV, -⟩ := exists_slice_le_subspace (k := n) (le_top : S ≤ ⊤) hS
      (by rw [finrank_top, Module.finrank_fin_fun]; omega)
    exact ⟨V, hSV⟩
  have hex_slice_sup_pt : ∀ (p : GrassmannPoint F (n + 1)) (W : GrassmannScheme F (n + 1) b),
      ∃ V : GrassmannScheme F (n + 1) n, p.1 ≤ V.1 ∧ W.1 ≤ V.1 := fun p W ↦ by
    obtain ⟨V, hpW⟩ := hex_slice_sup (p.1 ⊔ W.1) (by
      have hg := Submodule.finrank_sup_add_finrank_inf_eq p.1 W.1; rw [p.2, W.2] at hg; omega)
    exact ⟨V, le_sup_left.trans hpW, le_sup_right.trans hpW⟩
  have hrestrict_eq : ∀ {g : GrassmannScheme F (n + 1) b → ℝ}
      (hg_bool : IsBoolean g) (hg_deg : IsDegreeOne g)
      (V₁ V₂ : GrassmannScheme F (n + 1) n),
      (SimpleGraph.grassmannGraph F (Fin (n + 1) → F) n).Adj V₁ V₂ →
      (mkForm hg_bool hg_deg V₁).restrict (V₁.1 ⊓ V₂.1) =
        (mkForm hg_bool hg_deg V₂).restrict (V₁.1 ⊓ V₂.1) := by
    intro g hg_bool hg_deg V₁ V₂ hadj; rw [SimpleGraph.grassmannGraph_adj] at hadj
    refine SubspaceForm.eq_of_eval_eq_on hb2 (by omega)
      ((mkForm hg_bool hg_deg V₁).restrict_validOn
        (mkForm_spec hg_bool hg_deg V₁).1 inf_le_left (by rw [V₁.2]; omega))
      ((mkForm hg_bool hg_deg V₂).restrict_validOn
        (mkForm_spec hg_bool hg_deg V₂).1 inf_le_right (by rw [V₂.2]; omega))
      fun W hWU ↦ ?_
    rw [(mkForm hg_bool hg_deg V₁).restrict_eval (mkForm_spec hg_bool hg_deg V₁).1 hWU,
      (mkForm hg_bool hg_deg V₂).restrict_eval (mkForm_spec hg_bool hg_deg V₂).1 hWU,
      ← (mkForm_spec hg_bool hg_deg V₁).2 _ (hWU.trans inf_le_left),
      ← (mkForm_spec hg_bool hg_deg V₂).2 _ (hWU.trans inf_le_right)]
  have hpos_case : ∀ (g : GrassmannScheme F (n + 1) b → ℝ)
      (hg_bool : IsBoolean g) (hg_deg : IsDegreeOne g),
      (∀ V : GrassmannScheme F (n + 1) n, (mkForm hg_bool hg_deg V).IsPositive) →
      IsTrivial g := by
    intro g hg_bool hg_deg hall_pos
    let formOf := mkForm hg_bool hg_deg
    have hform_valid : ∀ V, (formOf V).ValidOn V.1 := fun V ↦ (mkForm_spec hg_bool hg_deg V).1
    have hform_eval : ∀ V {W : GrassmannScheme F (n + 1) b}, W.1 ≤ V.1 → g W = (formOf V).eval W :=
      fun V {_} hWV ↦ (mkForm_spec hg_bool hg_deg V).2 _ hWV
    have hadj_restrict : ∀ {V₁ V₂ : GrassmannScheme F (n + 1) n},
        (SimpleGraph.grassmannGraph F (Fin (n + 1) → F) n).Adj V₁ V₂ →
        (formOf V₁).restrict (V₁.1 ⊓ V₂.1) = (formOf V₂).restrict (V₁.1 ⊓ V₂.1) :=
      fun {V₁ V₂} hadj ↦ hrestrict_eq hg_bool hg_deg V₁ V₂ hadj
    have hprop_pt : ∀ {Q : GrassmannScheme F (n + 1) n → Prop} (p₀ : GrassmannPoint F (n + 1))
        (V₀ : GrassmannScheme F (n + 1) n), p₀.1 ≤ V₀.1 →
        (∀ {Z Z' : GrassmannScheme F (n + 1) n},
          (SimpleGraph.grassmannGraph F (Fin (n + 1) → F) n).Adj Z Z' →
          p₀.1 ≤ Z.1 → p₀.1 ≤ Z'.1 → Q Z → Q Z') →
        Q V₀ → ∀ V : GrassmannScheme F (n + 1) n, p₀.1 ≤ V.1 → Q V :=
      fun p₀ V₀ hp₀V₀ hstep hQ₀ V hp₀V ↦ by
        obtain ⟨w, hw⟩ := exists_walk_contains_point (by omega : 2 ≤ n) (by omega : n ≤ n + 1)
          p₀ hp₀V₀ hp₀V
        exact walk_prop_of_adj_le_subspace w hw hstep hQ₀
    by_cases hex_xy : ∃ (V₀ : GrassmannScheme F (n + 1) n) (p₀ : GrassmannPoint F (n + 1))
        (H₀ : Submodule F (Fin (n + 1) → F)), formOf V₀ = .xyNeg p₀ H₀
    · obtain ⟨V₀, p₀, H₀, hV₀_eq⟩ := hex_xy
      have hvalid₀ := hform_valid V₀; rw [hV₀_eq] at hvalid₀
      rcases hvalid₀ with ⟨hp₀V₀, hH₀V₀, hH₀_dim, hp₀H₀⟩; rw [V₀.2] at hH₀_dim
      have hprop_xy : ∀ V : GrassmannScheme F (n + 1) n, p₀.1 ≤ V.1 →
          ∃ H : Submodule F (Fin (n + 1) → F), formOf V = .xyNeg p₀ H :=
        hprop_pt p₀ V₀ hp₀V₀ (fun {Z Z'} hadj hpZ hpZ' ⟨HZ, hZ⟩ ↦ by
          have hrest := hadj_restrict hadj
          have hvalidZ := hform_valid Z; rw [hZ] at hrest hvalidZ
          have hp₀U : p₀.1 ≤ Z.1 ⊓ Z'.1 := le_inf hpZ hpZ'
          have hZ_rest : (SubspaceForm.xyNeg p₀ HZ).restrict (Z.1 ⊓ Z'.1) =
              .xyNeg p₀ ((Z.1 ⊓ Z'.1) ⊓ HZ) := by
            dsimp only [SubspaceForm.restrict]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp₀U h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h fun hle ↦ hvalidZ.2.2.2 (hp₀U.trans hle))]
          rw [hZ_rest] at hrest
          have hposZ' : (formOf Z').IsPositive := hall_pos Z'
          revert hposZ' hrest
          cases formOf Z' with
          | zero => intro hrest _; cases hrest
          | xPos _ | yNeg _ =>
            intro hrest _; dsimp only [SubspaceForm.restrict] at hrest; split_ifs at hrest
          | one | xNeg _ | yPos _ | xyPos _ _ =>
            intro _ hposZ'; unfold SubspaceForm.IsPositive at hposZ'; exact False.elim hposZ'
          | xyNeg p' H' =>
            intro hrest _; dsimp only [SubspaceForm.restrict] at hrest
            split_ifs at hrest
            exact ⟨H', by injection hrest with hp_eq _; rw [hp_eq]⟩)
          ⟨H₀, hV₀_eq⟩
      obtain ⟨u₀, hu₀p₀, hu₀0⟩ :=
        exists_mem_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank F p₀.1)
      have hp₀_span : p₀.1 = Submodule.span F {u₀} := (Submodule.eq_of_le_of_finrank_eq
        (span_singleton_le_of_mem hu₀p₀) ((finrank_span_singleton hu₀0).trans p₀.2.symm)).symm
      obtain ⟨r₀, hu₀_not_r₀, _, hH_eq_r₀⟩ := extend_hyperplane_step (f := g) hb2 hbn
        (Good := fun V H ↦ formOf V = .xyNeg p₀ H) hH₀V₀ hH₀_dim (hp₀V₀ hu₀p₀)
        (fun h ↦ hp₀H₀ (hp₀_span ▸ span_singleton_le_of_mem h)) hV₀_eq
        (fun V hu₀V ↦ by
          obtain ⟨H, hHV⟩ := hprop_xy V (hp₀_span ▸ span_singleton_le_of_mem hu₀V)
          have hval := hform_valid V; rw [hHV] at hval
          rcases hval with ⟨_, hHV_le, hH_dim, hp₀H⟩; rw [V.2] at hH_dim
          exact ⟨H, hHV_le, hH_dim,
            fun hu₀H ↦ hp₀H (hp₀_span ▸ span_singleton_le_of_mem hu₀H), hHV⟩)
        (fun {V H} hVH W hWV hWH ↦ by
          rw [hform_eval V hWV, hVH]
          simp [SubspaceForm.eval, xPoint_of_not_le (fun hp₀W ↦ by
            have hval := hform_valid V; rw [hVH] at hval; exact hval.2.2.2 (hp₀W.trans hWH)),
            hInd_of_le hWH])
        (fun {V H} hVH W hWV hWH _ ↦ by
          rw [hform_eval V hWV, hVH]
          have hp₀W : ¬ p₀.1 ≤ W.1 := by rwa [hp₀_span]
          simp [SubspaceForm.eval, xPoint_of_not_le hp₀W, hInd_of_not_le hWH])
      right; right; right; right; right; right; right
      refine ⟨p₀, r₀, fun horth ↦ hu₀_not_r₀ (horth hu₀p₀), funext fun W ↦ ?_⟩
      obtain ⟨V, hp₀V, hWV⟩ := hex_slice_sup_pt p₀ W; obtain ⟨H, hHV⟩ := hprop_xy V hp₀V
      have hval := hform_valid V; rw [hHV] at hval; rcases hval with ⟨_, hHV_le, hH_dim, _⟩
      rw [hform_eval V hWV, hHV,
        hH_eq_r₀ V H (hp₀V hu₀p₀) hHV_le (by rw [V.2] at hH_dim; exact hH_dim) hHV,
        SubspaceForm.eval]
      by_cases hWr₀ : W.1 ≤ orthSubmodule r₀.1
      · rw [hInd_of_le (le_inf hWV hWr₀), yPoint_of_le hWr₀]
      · rw [hInd_of_not_le (fun h ↦ hWr₀ (h.trans inf_le_right)), yPoint_of_not_le hWr₀]
    · have hsimple_cases : ∀ V : GrassmannScheme F (n + 1) n,
          formOf V = .zero ∨ (∃ p', formOf V = .xPos p') ∨ (∃ H', formOf V = .yNeg H') := by
        intro V; have hpos : (formOf V).IsPositive := hall_pos V
        cases hV : formOf V with
        | zero => exact Or.inl rfl
        | xPos p' => exact Or.inr (Or.inl ⟨p', rfl⟩)
        | yNeg H' => exact Or.inr (Or.inr ⟨H', rfl⟩)
        | xyNeg p' H' => exact absurd ⟨V, p', H', hV⟩ hex_xy
        | _ => unfold SubspaceForm.IsPositive at hpos; rw [hV] at hpos; exact False.elim hpos
      by_cases hex_x : ∃ (V₀ : GrassmannScheme F (n + 1) n) (p₀ : GrassmannPoint F (n + 1)),
          formOf V₀ = .xPos p₀
      · obtain ⟨V₀, p₀, hV₀_eq⟩ := hex_x
        have hp₀V₀ : p₀.1 ≤ V₀.1 := by have hval := hform_valid V₀; rw [hV₀_eq] at hval; exact hval
        have hprop_x : ∀ V : GrassmannScheme F (n + 1) n, p₀.1 ≤ V.1 → formOf V = .xPos p₀ :=
          hprop_pt p₀ V₀ hp₀V₀ (fun {Z Z'} hadj hpZ hpZ' hZ ↦ by
            have hrest := hadj_restrict hadj; rw [hZ] at hrest
            rw [show (SubspaceForm.xPos p₀).restrict (Z.1 ⊓ Z'.1) = .xPos p₀ from
              ite_eq_left_iff.mpr (fun h ↦ absurd (le_inf hpZ hpZ') h)] at hrest
            rcases hsimple_cases Z' with hZ' | ⟨p', hZ'⟩ | ⟨H', hZ'⟩
            · rw [hZ'] at hrest; simp [SubspaceForm.restrict] at hrest
            · rw [hZ'] at hrest; dsimp only [SubspaceForm.restrict] at hrest
              split_ifs at hrest; injection hrest with hp_eq; rw [hZ', hp_eq]
            · rw [hZ'] at hrest; dsimp only [SubspaceForm.restrict] at hrest; split_ifs at hrest)
            hV₀_eq
        right; right; left; refine ⟨p₀, funext fun W ↦ ?_⟩
        obtain ⟨V, hp₀V, hWV⟩ := hex_slice_sup_pt p₀ W; rw [hform_eval V hWV, hprop_x V hp₀V]; rfl
      · by_cases hex_y : ∃ (V₀ : GrassmannScheme F (n + 1) n)
            (H₀ : Submodule F (Fin (n + 1) → F)), formOf V₀ = .yNeg H₀
        · obtain ⟨V₀, H₀, hV₀_eq⟩ := hex_y
          have hval₀ := hform_valid V₀; rw [hV₀_eq] at hval₀
          rcases hval₀ with ⟨hH₀V₀, hH₀_dim⟩; rw [V₀.2] at hH₀_dim
          obtain ⟨u₀, hu₀V₀, hu₀H₀⟩ := IsConcreteLE.not_le_iff_exists.mp fun (hle : V₀.1 ≤ H₀) ↦ by
            have hd := Submodule.finrank_mono hle; rw [V₀.2] at hd; omega
          have hu₀0 : u₀ ≠ 0 := fun h0 ↦ hu₀H₀ (h0 ▸ H₀.zero_mem)
          have hex_slice_inter_V₀ : ∀ {S : Submodule F (Fin (n + 1) → F)},
              u₀ ∈ S → n - 1 ≤ Module.finrank F S →
              ∃ W : GrassmannScheme F (n + 1) b, u₀ ∈ W.1 ∧ W.1 ≤ V₀.1 ⊓ S := by
            intro S hu₀S hS_dim
            have hinf_dim : n - 2 ≤ Module.finrank F ↥(V₀.1 ⊓ S) := by
              have hle : Module.finrank F ↥(V₀.1 ⊔ S) ≤ n + 1 :=
                (Submodule.finrank_mono le_top).trans_eq
                  (by rw [finrank_top, Module.finrank_fin_fun])
              have hg := Submodule.finrank_sup_add_finrank_inf_eq V₀.1 S; rw [V₀.2] at hg; omega
            obtain ⟨Wu, hu₀Wu, hWu_inf⟩ := exists_slice_le_subspace (k := b) (U := V₀.1 ⊓ S)
              (span_singleton_le_of_mem ⟨hu₀V₀, hu₀S⟩)
              (by rw [finrank_span_singleton hu₀0]; omega) (by omega)
            exact ⟨Wu, hu₀Wu (Submodule.mem_span_singleton_self u₀), hWu_inf⟩
          have hy_of_u₀ : ∀ V : GrassmannScheme F (n + 1) n, u₀ ∈ V.1 →
              ∃ HV : Submodule F (Fin (n + 1) → F),
                formOf V = .yNeg HV ∧ HV ≤ V.1 ∧ Module.finrank F HV + 1 = n := fun V hu₀V ↦ by
            rcases hsimple_cases V with hV | ⟨p', hV⟩ | ⟨HV, hV⟩
            · exfalso
              obtain ⟨Wu, hu₀Wu, hWu_inf⟩ := hex_slice_inter_V₀ hu₀V (by rw [V.2]; omega)
              have h0 := hform_eval V (hWu_inf.trans inf_le_right); rw [hV] at h0
              have h1 := hform_eval V₀ (hWu_inf.trans inf_le_left); rw [hV₀_eq] at h1
              simp [SubspaceForm.eval, hInd_of_not_le (fun hle ↦ hu₀H₀ (hle hu₀Wu))] at h0 h1
              linarith
            · exact absurd ⟨V, p', hV⟩ hex_x
            · have hval := hform_valid V; rw [hV] at hval
              rcases hval with ⟨hHV_le, hHV_dim⟩; rw [V.2] at hHV_dim
              exact ⟨HV, hV, hHV_le, hHV_dim⟩
          obtain ⟨r₀, hu₀_not_r₀, hf_zero_r₀, hH_eq_r₀⟩ := extend_hyperplane_step (f := g) hb2 hbn
            (Good := fun V H ↦ formOf V = .yNeg H) hH₀V₀ hH₀_dim hu₀V₀ hu₀H₀ hV₀_eq
            (fun V hu₀V ↦ by
              obtain ⟨HV, hV, hHV_le, hHV_dim⟩ := hy_of_u₀ V hu₀V
              refine ⟨HV, hHV_le, hHV_dim, fun hu₀HV ↦ ?_, hV⟩
              obtain ⟨Whv, hu₀Whv, hWhv_inf⟩ := hex_slice_inter_V₀ hu₀HV (by omega)
              have hfV := hform_eval V ((hWhv_inf.trans inf_le_right).trans hHV_le)
              rw [hV] at hfV
              have hfV₀ := hform_eval V₀ (hWhv_inf.trans inf_le_left); rw [hV₀_eq] at hfV₀
              simp [SubspaceForm.eval, hInd_of_le (hWhv_inf.trans inf_le_right),
                hInd_of_not_le (fun hle ↦ hu₀H₀ (hle hu₀Whv))] at hfV hfV₀; linarith)
            (fun {V H} hVH W hWV hWH ↦ by
              rw [hform_eval V hWV, hVH]; simp [SubspaceForm.eval, hInd_of_le hWH])
            (fun {V H} hVH W hWV hWH _ ↦ by
              rw [hform_eval V hWV, hVH]; simp [SubspaceForm.eval, hInd_of_not_le hWH])
          right; right; right; right; right; left
          refine ⟨r₀, funext fun W ↦ ?_⟩
          by_cases hWr₀ : W.1 ≤ orthSubmodule r₀.1
          · rw [hf_zero_r₀ W hWr₀, yPoint_of_le hWr₀, sub_self]
          · obtain ⟨V, hu₀p_V, hWV⟩ := hex_slice_sup_pt (spanPoint F u₀ hu₀0) W
            have hu₀V : u₀ ∈ V.1 := hu₀p_V (Submodule.mem_span_singleton_self u₀)
            obtain ⟨HV, hV, hHV_le, hHV_dim⟩ := hy_of_u₀ V hu₀V
            rw [hform_eval V hWV, hV, hH_eq_r₀ V HV hu₀V hHV_le hHV_dim hV,
              yPoint_of_not_le hWr₀, sub_zero, SubspaceForm.eval,
              hInd_of_not_le (fun h ↦ hWr₀ (h.trans inf_le_right)), sub_zero]
        · left; ext W; obtain ⟨V, hWV⟩ := hex_slice_sup W.1 (by rw [W.2]; omega)
          rcases hsimple_cases V with hV | ⟨p', hV⟩ | ⟨H', hV⟩
          · rw [hform_eval V hWV, hV]; rfl
          · exact absurd ⟨V, p', hV⟩ hex_x
          · exact absurd ⟨V, H', hV⟩ hex_y
  intro f hf_bool hf_deg
  let formF := mkForm hf_bool hf_deg
  have hconn : (SimpleGraph.grassmannGraph F (Fin (n + 1) → F) n).Connected :=
    SimpleGraph.connected_grassmannGraph (by rw [Module.finrank_fin_fun]; omega)
  obtain ⟨V_base⟩ := hconn.nonempty
  have hsame_sign : ∀ V : GrassmannScheme F (n + 1) n,
      (formF V).IsPositive ↔ (formF V_base).IsPositive := fun V ↦ by
    obtain ⟨w⟩ := hconn V_base V
    exact walk_prop_of_adj_le_subspace (P := fun _ ↦ True)
      (Q := fun Z ↦ (formF Z).IsPositive ↔ (formF V_base).IsPositive) w
      (fun _ _ ↦ trivial) (fun {Z Z'} hadj _ _ hZ ↦ by
        rw [← (formF Z').restrict_isPositive (Z.1 ⊓ Z'.1), ← hrestrict_eq hf_bool hf_deg Z Z' hadj,
          (formF Z).restrict_isPositive (Z.1 ⊓ Z'.1)]
        exact hZ) Iff.rfl
  by_cases hbase_pos : (formF V_base).IsPositive
  · exact hpos_case f hf_bool hf_deg fun V ↦ (hsame_sign V).mpr hbase_pos
  · let g : GrassmannScheme F (n + 1) b → ℝ := fun W ↦ 1 - f W
    have hg_bool : IsBoolean g := hf_bool.one_sub
    have hg_deg : IsDegreeOne g := hf_deg.one_sub (by omega : 1 ≤ b)
    have hg_pos : ∀ V : GrassmannScheme F (n + 1) n,
        (mkForm hg_bool hg_deg V).IsPositive := fun V ↦ by
      have heq_neg : mkForm hg_bool hg_deg V = (formF V).neg := by
        refine SubspaceForm.eq_of_eval_eq_on hb2 (by rw [V.2]; omega)
          (mkForm_spec hg_bool hg_deg V).1
          (((formF V).neg_validOn V.1).mpr (mkForm_spec hf_bool hf_deg V).1) fun W hWV ↦ ?_
        rw [← (mkForm_spec hg_bool hg_deg V).2 W hWV,
          (formF V).neg_eval W, ← (mkForm_spec hf_bool hf_deg V).2 W hWV]
      rw [heq_neg, (formF V).neg_isPositive]; exact fun hpos ↦ hbase_pos ((hsame_sign V).mp hpos)
    rw [show f = fun W ↦ 1 - g W by ext W; dsimp only [g]; ring]
    exact (hpos_case g hg_bool hg_deg hg_pos).one_sub

end GraphPropagation

/-! ### 4. Main Theorems -/

section MainTheorems

/-- **One-sided induction step**: if $J_q(a + b, b)$ is degree-one trivial
with $a, b \ge 2$, then $J_q(a' + b, b)$ is degree-one trivial for all $a' \ge a$. -/
theorem dot_step {F : Type*} [Field F] [Fintype F] {a b : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : IsDegreeOneTrivial F (a + b) b) :
    ∀ a' ≥ a, IsDegreeOneTrivial F (a' + b) b := by
  intro a' ha'
  induction a', ha' using Nat.le_induction with
  | base => exact h
  | succ k hk ih =>
    have hstep := dot_step_succ hb (by omega : b + 2 ≤ k + b) ih
    rwa [show k + 1 + b = (k + b) + 1 by omega]

/-- **Two-sided induction step**: if $J_q(a + b, b)$ is degree-one trivial
with $a, b \ge 2$, then $J_q(a' + b', b')$ is degree-one trivial for all $a' \ge a$ and
$b' \ge b$. -/
theorem dot_step_both {F : Type*} [Field F] [Fintype F] {a b : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : IsDegreeOneTrivial F (a + b) b) :
    ∀ a' ≥ a, ∀ b' ≥ b, IsDegreeOneTrivial F (a' + b') b' := by
  intro a' ha' b' hb'
  have h2 : IsDegreeOneTrivial F (b + a') a' := by
    have h1 := dot_step ha hb h a' ha'; rw [Nat.add_comm] at h1; exact dot_duality h1
  have h3 := dot_step hb (by omega : 2 ≤ a') h2 b' hb'
  rw [Nat.add_comm] at h3; exact dot_duality h3

/-- Explicit threshold $N_{\mathrm{main}}(q) = 2(\max(N_{\mathrm{list}}(q), 4) - 2)$ from the
proof of Theorem 1.2 (`exposition.tex:401-406`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def nMain (F : Type*) [Field F] [Fintype F] : ℕ :=
  2 * (max (Classical.choose (exists_coeff_four_values F)) 4 - 2)

/-- Definitional unfolding of `nMain`. -/
theorem nMain_def (F : Type*) [Field F] [Fintype F] :
    nMain F = 2 * (max (Classical.choose (exists_coeff_four_values F)) 4 - 2) := rfl

private lemma dot_of_ge_nList_two (F : Type*) [Field F] [Fintype F]
    {m : ℕ} (hm : max (Classical.choose (exists_coeff_four_values F)) 4 ≤ m) :
    IsDegreeOneTrivial F m 2 := by
  intro f hf_bool hf_deg
  have hm3 : 3 ≤ m := by
    have := le_max_right (Classical.choose (exists_coeff_four_values F)) 4; omega
  rcases Classical.choose_spec (exists_coeff_four_values F) m (le_trans (le_max_left _ 4) hm)
    f hf_bool hf_deg with ⟨c, hc_eq, hc_mem⟩ | ⟨c, hc_eq, hc_mem⟩
  · exact isTrivial_of_coeff_mem_four_values' hm3 hf_bool hc_eq
      (fun p ↦ (isStep1Coeff_def F (c p)).mpr (hc_mem p))
  · rw [show f = fun U ↦ 1 - (1 - f U) by ext U; ring]
    exact (isTrivial_of_coeff_mem_four_values' hm3 hf_bool.one_sub hc_eq
      (fun p ↦ (isStep1Coeff_def F (c p)).mpr (hc_mem p))).one_sub

/-- **Main classification theorem** (Theorem 1.2, `exposition.tex:99-101`, explicit threshold):
for every finite field $F$, if $n \ge N_{\mathrm{main}}(F)$ and $\min(k, n - k) \ge 2$, then
$J_q(n, k)$ is degree-one trivial. -/
theorem grassmann_is_dot (F : Type*) [Field F] [Fintype F] {n k : ℕ}
    (hn : nMain F ≤ n) (hk : 2 ≤ min k (n - k)) :
    IsDegreeOneTrivial F n k := by
  let N₀ := max (Classical.choose (exists_coeff_four_values F)) 4
  have hN₀ : 4 ≤ N₀ := le_max_right _ 4
  have hdot_ab := dot_step_both (by omega : 2 ≤ N₀ - 2) le_rfl
    (dot_of_ge_nList_two F (by dsimp only [N₀]; omega))
    (max k (n - k)) (by rw [nMain_def] at hn; dsimp only [N₀] at hn ⊢; omega) (min k (n - k)) hk
  rw [show max k (n - k) + min k (n - k) = n by omega] at hdot_ab
  rcases le_total k (n - k) with hle | hge
  · rwa [min_eq_left hle] at hdot_ab
  · rw [min_eq_right hge] at hdot_ab
    have hnk_k : (n - k) + k = n := Nat.sub_add_cancel (by omega : k ≤ n)
    have hdual := dot_duality (by rwa [hnk_k] : IsDegreeOneTrivial F ((n - k) + k) (n - k))
    rwa [hnk_k] at hdual

/-- **Main classification theorem** (Theorem 1.2, `exposition.tex:99-101`, existential form):
for every finite field $F$, there exists $N_{\mathrm{main}} \in \mathbb{N}$ such that for all
$n \ge N_{\mathrm{main}}$ and all $k \in \mathbb{N}$ with $\min(k, n - k) \ge 2$, the Grassmann
scheme $J_q(n, k)$ is degree-one trivial. -/
theorem exists_nat_dot (F : Type*) [Field F] [Fintype F] :
    ∃ N_main : ℕ, ∀ n ≥ N_main, ∀ k : ℕ, 2 ≤ min k (n - k) →
      IsDegreeOneTrivial F n k :=
  ⟨nMain F, fun _ hn _ hk ↦ grassmann_is_dot F hn hk⟩

end MainTheorems

end Papers.arxiv_2606_23465
