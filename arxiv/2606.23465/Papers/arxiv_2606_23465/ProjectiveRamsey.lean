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

import Papers.arxiv_2606_23465.AffineRamsey
import Mathlib.Combinatorics.Pigeonhole

/-!
# Projective Vector-Space Ramsey Theorem from Affine Ramsey

This module formalizes Appendix B.2 ("Projective Ramsey from Affine Ramsey",
`exposition.tex:662-693`) of Yuval Filmus, *Boolean degree one functions on the Grassmann scheme*
(`arXiv:2606.23465v2`), deriving Proposition B.3 (projective vector-space Ramsey theorem) from
Proposition B.1 (affine vector-space Ramsey theorem, in `AffineRamsey.lean`) via Lemma B.4.

## Main declarations

- `Papers.arxiv_2606_23465.ramsey_projective_helper_submodule`,
  `Papers.arxiv_2606_23465.ramsey_projective_helper_fin`,
  `Papers.arxiv_2606_23465.ramsey_projective_helper_fin_nat`: inductive echelon-coloring lemma
  (Lemma B.4, `exposition.tex:674-676`).
- `Papers.arxiv_2606_23465.exists_mono_projective_subspace_submodule`,
  `Papers.arxiv_2606_23465.exists_mono_projective_subspace_fin`,
  `Papers.arxiv_2606_23465.exists_mono_projective_subspace_fin_nat`,
  `Papers.arxiv_2606_23465.exists_mono_projective_subspace_grassmann`: projective vector-space
  Ramsey theorem yielding a monochromatic $r$-dimensional subspace (Proposition B.3,
  `exposition.tex:667-669`).

## Source correspondence

Corresponds to `exposition.tex` (`arXiv:2606.23465v2`), Appendix B.2 (`exposition.tex:662-693`):
- Lemma B.4 (`exposition.tex:674-676`): `ramsey_projective_helper_submodule`,
  `ramsey_projective_helper_fin`, `ramsey_projective_helper_fin_nat`.
- Proposition B.3 (`exposition.tex:667-669`): `exists_mono_projective_subspace_submodule`,
  `exists_mono_projective_subspace_fin`, `exists_mono_projective_subspace_fin_nat`,
  `exists_mono_projective_subspace_grassmann`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23465

open scoped LinearAlgebra.Projectivization

/-! ### 1. Helper Lemma (Lemma B.4) -/

section ProjectiveHelper

private lemma exists_compl_point_of_finrank_pos {F W : Type*} [Field F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (hW : 1 ≤ Module.finrank F W) :
    ∃ (e : W) (V : Submodule F W),
      e ≠ 0 ∧ e ∉ V ∧ Module.finrank F V + 1 = Module.finrank F W := by
  have hWne : (⊤ : Submodule F W) ≠ ⊥ := by
    intro hbot
    have h0 : Module.finrank F W = 0 := by
      simpa using congrArg (fun S : Submodule F W ↦ Module.finrank F S) hbot
    omega
  obtain ⟨e, -, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  obtain ⟨V, hV⟩ := Submodule.exists_isCompl (Submodule.span F {e})
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F {e}) V
  rw [hV.sup_eq_top, hV.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    finrank_span_singleton he0] at hdim
  have heV : e ∉ V := by
    intro he_in
    have he_inf : e ∈ Submodule.span F {e} ⊓ V :=
      ⟨Submodule.mem_span_singleton_self e, he_in⟩
    rw [hV.inf_eq_bot] at he_inf
    exact he0 (by simpa using he_inf)
  exact ⟨e, V, he0, heV, by omega⟩

private lemma add_not_mem_ne_zero {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    {e : W} {V : Submodule F W} (heV : e ∉ V) {v : W} (hv : v ∈ V) :
    e + v ≠ 0 := by
  intro h0
  have he_eq : e = -v := eq_neg_of_add_eq_zero_left h0
  exact heV (he_eq ▸ V.neg_mem hv)

private lemma mk_smul_eq {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    {c : F} {v w : W} (hv : v ≠ 0) (hw : w ≠ 0) (hvw : c • v = w) :
    Projectivization.mk F v hv = Projectivization.mk F w hw :=
  ((Projectivization.mk_eq_mk_iff' F w v hw hv).mpr ⟨c, hvw⟩).symm

/-- Coordinate-free **Lemma B.4** (`exposition.tex:674-676`): for every finite field $F$, finite
palette $\kappa$, and $r \in \mathbb{N}$, there exists $N_{\mathrm{help}}$ such that any
finite-dimensional $F$-vector space $W$ with $\dim W \ge N_{\mathrm{help}}$ and any point coloring
$\chi : \mathbb{P}(W) \to \kappa$ admits $r$ linearly independent vectors $e_0, \dots, e_{r-1}$
in $W$ and colors $\gamma_0, \dots, \gamma_{r-1} \in \kappa$ such that for every nonzero linear
combination $\sum_i a_i e_i$, the color of $\langle \sum_i a_i e_i \rangle$ equals $\gamma_j$
where $j$ is the least index with $a_j \ne 0$. -/
theorem ramsey_projective_helper_submodule
    (F : Type*) [Field F] [Finite F] (κ : Type*) [Finite κ] [Nonempty κ] (r : ℕ) :
    ∃ N_help : ℕ, ∀ {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W],
      N_help ≤ Module.finrank F W → ∀ χ : ℙ F W → κ,
        ∃ (e : Fin r → W) (γ : Fin r → κ),
          LinearIndependent F e ∧
          ∀ (a : Fin r → F) (j : Fin r), a j ≠ 0 → (∀ i < j, a i = 0) →
            ∀ hne : (∑ i : Fin r, a i • e i) ≠ 0,
              χ (Projectivization.mk F (∑ i : Fin r, a i • e i) hne) = γ j := by
  induction r with
  | zero =>
    refine ⟨0, fun {W} _ _ _ _ _ ↦ ?_⟩
    exact ⟨Fin.elim0, Fin.elim0, linearIndependent_empty_type,
      fun _ j ↦ Fin.elim0 j⟩
  | succ r ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨N_aff, hN_aff⟩ := exists_mono_affine_subspace_submodule F κ m
    refine ⟨N_aff + 1, fun {W} _ _ _ hWdim χ ↦ ?_⟩
    obtain ⟨e₀, V, _, he₀V, hVdim⟩ :=
      exists_compl_point_of_finrank_pos (by omega : 1 ≤ Module.finrank F W)
    have hV_aff : N_aff ≤ Module.finrank F V := by omega
    have hadd_ne : ∀ v : V, e₀ + (v : W) ≠ 0 :=
      fun v ↦ add_not_mem_ne_zero he₀V v.2
    let χ_V : V → κ := fun v ↦ χ (Projectivization.mk F (e₀ + (v : W)) (hadd_ne v))
    obtain ⟨γ₀, u_sub, W_sub, hW_sub_dim, hW_sub_mono⟩ := hN_aff hV_aff χ_V
    let W_amb : Submodule F W := W_sub.map V.subtype
    have hW_amb_dim : Module.finrank F W_amb = m :=
      (Submodule.finrank_map_subtype_eq V W_sub).trans hW_sub_dim
    have hW_amb_le_V : W_amb ≤ V := Submodule.map_subtype_le V W_sub
    let χ_W : ℙ F W_amb → κ :=
      fun p ↦ χ (Projectivization.map W_amb.subtype Subtype.coe_injective p)
    obtain ⟨e_rest, γ_rest, he_rest_li, he_rest_col⟩ :=
      hm (le_of_eq hW_amb_dim.symm) χ_W
    let e₁ : W := e₀ + (u_sub : W)
    have he₁_not_V : e₁ ∉ V := by
      intro he₁V
      exact he₀V (by simpa [e₁] using V.sub_mem he₁V u_sub.2)
    have he₁_not_W_amb : e₁ ∉ W_amb := fun hmem ↦ he₁_not_V (hW_amb_le_V hmem)
    let e_all : Fin (r + 1) → W := Fin.cons e₁ (fun i ↦ (e_rest i : W))
    let γ_all : Fin (r + 1) → κ := Fin.cons γ₀ γ_rest
    have he_rest_amb_li : LinearIndependent F (fun i : Fin r ↦ (e_rest i : W)) :=
      he_rest_li.map' W_amb.subtype (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)
    have he_all_li : LinearIndependent F e_all := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      rw [Fin.sum_univ_succ] at ha
      simp only [e_all, Fin.cons_zero, Fin.cons_succ] at ha
      have hrest_mem : ∑ i : Fin r, a i.succ • (e_rest i : W) ∈ W_amb :=
        Submodule.sum_mem W_amb fun i _ ↦ W_amb.smul_mem _ (e_rest i).2
      have ha0 : a 0 = 0 := by
        by_contra ha0_ne
        have he₁_eq : e₁ = -(a 0)⁻¹ • ∑ i : Fin r, a i.succ • (e_rest i : W) := by
          have h1 : a 0 • e₁ = -∑ i : Fin r, a i.succ • (e_rest i : W) :=
            eq_neg_of_add_eq_zero_left ha
          calc e₁ = (a 0)⁻¹ • (a 0 • e₁) := by
                rw [smul_smul, inv_mul_cancel₀ ha0_ne, one_smul]
            _ = -(a 0)⁻¹ • ∑ i : Fin r, a i.succ • (e_rest i : W) := by
                rw [h1, smul_neg, neg_smul]
        exact he₁_not_W_amb (he₁_eq ▸ W_amb.smul_mem _ hrest_mem)
      rw [ha0, zero_smul, zero_add] at ha
      have ha_rest : ∀ i : Fin r, a i.succ = 0 :=
        Fintype.linearIndependent_iff.mp he_rest_amb_li (fun i ↦ a i.succ) ha
      intro k
      induction k using Fin.cases with
      | zero => exact ha0
      | succ i => exact ha_rest i
    refine ⟨e_all, γ_all, he_all_li, fun a j hj hmin hne ↦ ?_⟩
    induction j using Fin.cases with
    | zero =>
      have hsum_eq : ∑ i : Fin (r + 1), a i • e_all i =
          a 0 • (e₀ + ((u_sub : W) + (a 0)⁻¹ • ∑ i : Fin r, a i.succ • (e_rest i : W))) := by
        rw [Fin.sum_univ_succ]
        simp only [e_all, Fin.cons_zero, Fin.cons_succ, e₁, smul_add]
        rw [smul_smul, mul_inv_cancel₀ hj, one_smul]
        abel
      have hrest_mem_Wamb :
          (a 0)⁻¹ • ∑ i : Fin r, a i.succ • (e_rest i : W) ∈ W_amb :=
        W_amb.smul_mem _ (Submodule.sum_mem W_amb fun i _ ↦ W_amb.smul_mem _ (e_rest i).2)
      obtain ⟨w_sub, hw_sub, hw_eq⟩ := Submodule.mem_map.mp hrest_mem_Wamb
      have hpt_eq : Projectivization.mk F (∑ i : Fin (r + 1), a i • e_all i) hne =
          Projectivization.mk F (e₀ + ((w_sub + u_sub : V) : W)) (hadd_ne (w_sub + u_sub)) := by
        apply mk_smul_eq (c := (a 0)⁻¹) hne (hadd_ne (w_sub + u_sub))
        rw [hsum_eq, smul_smul, inv_mul_cancel₀ hj, one_smul, Submodule.coe_add, ← hw_eq,
          Submodule.coe_subtype, add_comm (u_sub : W) (w_sub : W)]
      rw [hpt_eq]
      exact hW_sub_mono w_sub hw_sub
    | succ k =>
      have ha0 : a 0 = 0 := hmin 0 (Fin.succ_pos k)
      have hmin_rest : ∀ i : Fin r, i < k → a i.succ = 0 :=
        fun i hi ↦ hmin i.succ (Fin.succ_lt_succ_iff.mpr hi)
      have hsum_vec : ∑ i : Fin (r + 1), a i • e_all i =
          ((∑ i : Fin r, a i.succ • e_rest i : W_amb) : W) := by
        rw [Fin.sum_univ_succ, ha0, zero_smul, zero_add]
        simp only [e_all, Fin.cons_succ, Submodule.coe_sum, Submodule.coe_smul]
      have hne_amb : (∑ i : Fin r, a i.succ • e_rest i) ≠ 0 := by
        intro h0
        apply hne
        rw [hsum_vec, h0, Submodule.coe_zero]
      have hpt_eq : Projectivization.mk F (∑ i : Fin (r + 1), a i • e_all i) hne =
          Projectivization.map W_amb.subtype Subtype.coe_injective
            (Projectivization.mk F (∑ i : Fin r, a i.succ • e_rest i) hne_amb) := by
        apply mk_smul_eq (c := 1) hne (Subtype.coe_injective.ne hne_amb)
        rw [one_smul, hsum_vec]
      rw [hpt_eq]
      exact he_rest_col (fun i ↦ a i.succ) k hj hmin_rest hne_amb

/-- **Lemma B.4** (`exposition.tex:674-676`) on `Fin n → F`. -/
theorem ramsey_projective_helper_fin
    (F : Type*) [Field F] [Finite F] (κ : Type*) [Finite κ] [Nonempty κ] (r : ℕ) :
    ∃ N_help : ℕ, ∀ n ≥ N_help, ∀ χ : ℙ F (Fin n → F) → κ,
      ∃ (e : Fin r → Fin n → F) (γ : Fin r → κ),
        LinearIndependent F e ∧
        ∀ (a : Fin r → F) (j : Fin r), a j ≠ 0 → (∀ i < j, a i = 0) →
          ∀ hne : (∑ i : Fin r, a i • e i) ≠ 0,
            χ (Projectivization.mk F (∑ i : Fin r, a i • e i) hne) = γ j := by
  obtain ⟨N_help, hN_help⟩ := ramsey_projective_helper_submodule F κ r
  exact ⟨N_help, fun n hn χ ↦
    hN_help (by simpa [Module.finrank_fin_fun] using hn) χ⟩

/-- Natural-number palette variant of Lemma B.4 (`exposition.tex:674-676`) for `Fin c` colors
(`0 < c`). -/
theorem ramsey_projective_helper_fin_nat
    (F : Type*) [Field F] [Finite F] (c : ℕ) (hc : 0 < c) (r : ℕ) :
    ∃ N_help : ℕ, ∀ n ≥ N_help, ∀ χ : ℙ F (Fin n → F) → Fin c,
      ∃ (e : Fin r → Fin n → F) (γ : Fin r → Fin c),
        LinearIndependent F e ∧
        ∀ (a : Fin r → F) (j : Fin r), a j ≠ 0 → (∀ i < j, a i = 0) →
          ∀ hne : (∑ i : Fin r, a i • e i) ≠ 0,
            χ (Projectivization.mk F (∑ i : Fin r, a i • e i) hne) = γ j := by
  have : Nonempty (Fin c) := Fin.pos_iff_nonempty.mp hc
  exact ramsey_projective_helper_fin F (Fin c) r

end ProjectiveHelper

/-! ### 2. Projective Vector-Space Ramsey Theorem (Proposition B.3) -/

section ProjectiveRamsey

private lemma exists_min_nonzero_index {F : Type*} [Zero F] {m : ℕ}
    {a : Fin m → F} (hne : ∃ i : Fin m, a i ≠ 0) :
    ∃ j : Fin m, a j ≠ 0 ∧ ∀ i < j, a i = 0 := by
  classical
  let s : Finset (Fin m) := Finset.univ.filter (fun i ↦ a i ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  refine ⟨s.min' hs, (Finset.mem_filter.mp (s.min'_mem hs)).2, fun i hi ↦ ?_⟩
  by_contra hai
  have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩
  exact absurd (s.min'_le i his) (not_le_of_gt hi)

/-- Coordinate-free **Proposition B.3** (`exposition.tex:667-669`): for every finite field $F$,
finite nonempty palette $\kappa$, and $r \in \mathbb{N}$, there exists $N_{\mathrm{pro}}$ such that
any finite-dimensional $F$-vector space $W$ with $\dim W \ge N_{\mathrm{pro}}$ and any point
coloring $\chi : \mathbb{P}(W) \to \kappa$ admits a monochromatic $r$-dimensional subspace
$U \le W$. -/
theorem exists_mono_projective_subspace_submodule
    (F : Type*) [Field F] [Finite F] (κ : Type*) [Finite κ] [Nonempty κ] (r : ℕ) :
    ∃ N_pro : ℕ, ∀ {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W],
      N_pro ≤ Module.finrank F W → ∀ χ : ℙ F W → κ,
        ∃ (col : κ) (U : Submodule F W),
          Module.finrank F U = r ∧
          ∀ (v : W) (hv : v ≠ 0), v ∈ U → χ (Projectivization.mk F v hv) = col := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  let c : ℕ := Fintype.card κ
  obtain ⟨N_pro, hN_pro⟩ := ramsey_projective_helper_submodule F κ (c * r)
  refine ⟨N_pro, fun {W} _ _ _ hWdim χ ↦ ?_⟩
  obtain ⟨e, γ, he_li, he_col⟩ := hN_pro hWdim χ
  have hmul_le : Fintype.card κ * r ≤ Fintype.card (Fin (c * r)) := by
    rw [Fintype.card_fin]
  obtain ⟨col, hcol_card⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (f := γ) hmul_le
  let fiber : Finset (Fin (c * r)) := Finset.univ.filter (fun i ↦ γ i = col)
  have hr_le_fiber : r ≤ fiber.card := hcol_card
  obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq hr_le_fiber
  let emb : Fin r ↪ Fin (c * r) :=
    (I.orderEmbOfFin hI_card).toEmbedding
  let eI : Fin r → W := fun k ↦ e (emb k)
  have heI_li : LinearIndependent F eI := he_li.comp emb emb.injective
  let U : Submodule F W := Submodule.span F (Set.range eI)
  refine ⟨col, U, by simpa [U] using finrank_span_eq_card heI_li, fun v hv hvU ↦ ?_⟩
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hvU
  let a : Fin (c * r) → F := fun i ↦
    if hi : i ∈ Set.range emb then b hi.choose else 0
  have ha_emb : ∀ k : Fin r, a (emb k) = b k := by
    intro k
    have hk : emb k ∈ Set.range emb := ⟨k, rfl⟩
    dsimp only [a]
    rw [dite_eq_left hk]
    exact congrArg b (emb.injective hk.choose_spec)
  have ha_not : ∀ i : Fin (c * r), i ∉ Set.range emb → a i = 0 := fun i hi ↦
    dite_eq_right_iff.mpr fun h ↦ absurd h hi
  have hsum_eq : ∑ i : Fin (c * r), a i • e i = v := by
    rw [← hb, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ emb.injective h)]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [ha_emb k]
    · intro i _ hi_not
      have hi_not_range : i ∉ Set.range emb := fun ⟨k, hk⟩ ↦
        hi_not (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
      rw [ha_not i hi_not_range, zero_smul]
  have ha_ne : ∃ i : Fin (c * r), a i ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hv0 : v = 0 := by
      rw [← hsum_eq]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hnone i, zero_smul]
    exact hv hv0
  obtain ⟨j, hj_ne, hj_min⟩ := exists_min_nonzero_index ha_ne
  have hj_range : j ∈ Set.range emb := by
    by_contra hj_not
    exact hj_ne (ha_not j hj_not)
  have hj_col : γ j = col := by
    obtain ⟨k, rfl⟩ := hj_range
    exact (Finset.mem_filter.mp (hI_sub (I.orderEmbOfFin_mem hI_card k))).2
  have hne_sum : (∑ i : Fin (c * r), a i • e i) ≠ 0 := hsum_eq ▸ hv
  have hpt : Projectivization.mk F v hv =
      Projectivization.mk F (∑ i : Fin (c * r), a i • e i) hne_sum := by
    apply mk_smul_eq (c := 1) hv hne_sum
    rw [one_smul, hsum_eq]
  rw [hpt, he_col a j hj_ne hj_min hne_sum, hj_col]

/-- **Proposition B.3** (`exposition.tex:667-669`) on `Fin n → F`: for every finite field $F$,
finite nonempty palette $\kappa$, and $r \in \mathbb{N}$, there exists $N_{\mathrm{pro}}$ such that
for all $n \ge N_{\mathrm{pro}}$, every coloring $\chi : \mathbb{P}(F^n) \to \kappa$ admits a
monochromatic $r$-dimensional subspace of $F^n$. -/
theorem exists_mono_projective_subspace_fin
    (F : Type*) [Field F] [Finite F] (κ : Type*) [Finite κ] [Nonempty κ] (r : ℕ) :
    ∃ N_pro : ℕ, ∀ n ≥ N_pro, ∀ χ : ℙ F (Fin n → F) → κ,
      ∃ (col : κ) (U : Submodule F (Fin n → F)),
        Module.finrank F U = r ∧
        ∀ (v : Fin n → F) (hv : v ≠ 0), v ∈ U → χ (Projectivization.mk F v hv) = col := by
  obtain ⟨N_pro, hN_pro⟩ := exists_mono_projective_subspace_submodule F κ r
  exact ⟨N_pro, fun n hn χ ↦
    hN_pro (by simpa [Module.finrank_fin_fun] using hn) χ⟩

/-- Natural-number palette variant of Proposition B.3 (`exposition.tex:667-669`) for `Fin c` colors
(`0 < c`). -/
theorem exists_mono_projective_subspace_fin_nat
    (F : Type*) [Field F] [Finite F] (c : ℕ) (hc : 0 < c) (r : ℕ) :
    ∃ N_pro : ℕ, ∀ n ≥ N_pro, ∀ χ : ℙ F (Fin n → F) → Fin c,
      ∃ (col : Fin c) (U : Submodule F (Fin n → F)),
        Module.finrank F U = r ∧
        ∀ (v : Fin n → F) (hv : v ≠ 0), v ∈ U → χ (Projectivization.mk F v hv) = col := by
  have : Nonempty (Fin c) := Fin.pos_iff_nonempty.mp hc
  exact exists_mono_projective_subspace_fin F (Fin c) r

/-- `GrassmannPoint` variant of Proposition B.3 (`exposition.tex:667-669`), used directly in the
proof of Lemma 2.3 (`exists_homogeneous_subspace`). -/
theorem exists_mono_projective_subspace_grassmann
    (F : Type*) [Field F] [Finite F] (κ : Type*) [Finite κ] [Nonempty κ] (r : ℕ) :
    ∃ N_pro : ℕ, ∀ n ≥ N_pro, ∀ χ : GrassmannPoint F n → κ,
      ∃ (col : κ) (U : Submodule F (Fin n → F)),
        Module.finrank F U = r ∧ ∀ p : GrassmannPoint F n, p.1 ≤ U → χ p = col := by
  obtain ⟨N_pro, hN_pro⟩ := exists_mono_projective_subspace_fin F κ r
  refine ⟨N_pro, fun n hn χ ↦ ?_⟩
  obtain ⟨col, U, hUdim, hUmono⟩ :=
    hN_pro n hn (fun x ↦ χ (pointEquivProjectivization F n x))
  refine ⟨col, U, hUdim, fun p hpU ↦ ?_⟩
  obtain ⟨v, hv, rfl⟩ := exists_rep_point p
  have hvU : v ∈ U := (Submodule.span_singleton_le_iff_mem v U).mp hpU
  simpa [pointEquivProjectivization_mk] using hUmono v hv hvU

end ProjectiveRamsey

end Papers.arxiv_2606_23465
