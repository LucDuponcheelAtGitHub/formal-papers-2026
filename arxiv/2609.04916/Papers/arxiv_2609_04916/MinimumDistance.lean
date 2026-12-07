module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muskan Khaneja, Prasant Singh, "Minimum
   Schubert Codewords and Second-Minimum Grassmann Codewords", arXiv:2609.04916 (v2),
   https://arxiv.org/abs/2609.04916v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2609_04916.WeightInequality

import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Minimum Distance of Schubert Codes and Minimum-Weight Codeword Properties

This module formalizes Section 2 (Theorem 2.5 and Remark 2.6) of Muskan Khaneja and Prasant Singh,
*Minimum Schubert Codewords and Second-Minimum Grassmann Codewords* (`arXiv:2609.04916v2`),
originally due to Xiang and Ghorpade–Singh:

1. **Minimum distance of Schubert codes** (`minimumDistance_schubertCode`, Theorem 2.5):
   $d(C_\alpha(\ell, m)) = q^{\delta(\alpha)}$.
2. **Inductive minimum-weight properties** (`minimum_weight_schubertEval_properties`,
   Theorem 2.5, and `card_schubertSupport_le_penultimate_of_minimum_weight`, Remark 2.6): if
   $\ell + 1 \ge 2$ and $\mathrm{wt}(c_f) = q^{\delta(\alpha)}$, then $\mathrm{wt}(c_{f \wedge x}) =
   q^{\delta(\alpha')}$ for every $x \in F$, either $(t = 1 \wedge t' = 0)$ or $(t' = t \ge 2 \wedge
   \alpha_{\ell+1} = \alpha_\ell + 1)$, and $\theta_2$ satisfies Remark 2.6.

## Main declarations

- `Papers.arxiv_2609_04916.minimumDistance_schubertCode`,
  `Papers.arxiv_2609_04916.exists_minimum_weight_schubertCode`: Theorem 2.5 (minimum distance
  and attainment).
- `Papers.arxiv_2609_04916.minimum_weight_schubertEval_properties`,
  `Papers.arxiv_2609_04916.hammingNorm_schubertEval_ineq_eq_of_minimum_weight`: Theorem 2.5
  (inductive properties and equality in the weight inequality).
- `Papers.arxiv_2609_04916.card_schubertSupport_le_penultimate_of_minimum_weight`: Remark 2.6.

## Source correspondence

- Section 2 (`main.tex`, lines 306–317): Theorem 2.5
  (`minimum_weight_codewords`) and Remark 2.6 (`theta_2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04916

open scoped BigOperators
open scoped Papers.arxiv_2609_04916

section MinimumDistance

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma natCard_submodule_eq_pow [Fintype F] [FiniteDimensional F V] (W : Submodule F V) :
    Nat.card W = Fintype.card F ^ Module.finrank F W := by
  rw [Nat.card_congr (Module.finBasis F W).equivFun.toEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card, Nat.card_fin]

private lemma schubertCodimETrunc_le_schubertCodimE [FiniteDimensional F V] {ℓ m : ℕ}
    (hℓ_pos : 1 ≤ ℓ) {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α)
    (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m) (f : ⋀[F]^(m - (ℓ + 1)) V) :
    schubertCodimETrunc hℓ_pos A b hℓ f ≤ schubertCodimE A b hℓ f := by
  rw [schubertCodimETrunc_def, schubertCodimE_def]
  set E := schubertKernelSubspace A b hℓ f
  set A₁ := A.subspace ⟨ℓ - 1, by omega⟩
  set A₂ := A.subspace (Fin.last ℓ)
  have hE_le : E ≤ A₂ := schubertKernelSubspace_le_last A b hℓ f
  have hA_le : A₁ ≤ A₂ := A.mono (Fin.mk_le_mk.mpr (by omega))
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq E A₁
  have hsup : Module.finrank F ↥(E ⊔ A₁) ≤ Module.finrank F A₂ :=
    Submodule.finrank_mono (sup_le hE_le hA_le)
  have hinf : Module.finrank F ↥(E ⊓ A₁) ≤ Module.finrank F A₁ :=
    Submodule.finrank_mono inf_le_right
  omega

private lemma card_schubertActiveFinset [Fintype F] [FiniteDimensional F V] {ℓ m : ℕ}
    {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
    (hℓ : ℓ ≤ m) (f : ⋀[F]^(m - (ℓ + 1)) V) :
    (schubertActiveFinset A b hℓ f).card =
      Fintype.card F ^ (α (Fin.last ℓ) - schubertCodimE A b hℓ f) *
        (Fintype.card F ^ schubertCodimE A b hℓ f - 1) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  set E := schubertKernelSubspace A b hℓ f
  set E' := E.comap (A.subspace (Fin.last ℓ)).subtype
  have hE_le : E ≤ A.subspace (Fin.last ℓ) := schubertKernelSubspace_le_last A b hℓ f
  have hE'_dim : Module.finrank F E' = α (Fin.last ℓ) - schubertCodimE A b hℓ f := by
    rw [schubertCodimE_def, A.finrank_subspace]
    have h1 := (Submodule.comapSubtypeEquivOfLe hE_le).finrank_eq
    have h2 : Module.finrank F E ≤ Module.finrank F (A.subspace (Fin.last ℓ)) :=
      Submodule.finrank_mono hE_le
    rw [A.finrank_subspace] at h2
    have h1' : Module.finrank F E' = Module.finrank F E := by simpa [E'] using h1
    rw [h1', Nat.sub_sub_self h2]
  have hcard_total : Fintype.card (A.subspace (Fin.last ℓ)) = Fintype.card F ^ α (Fin.last ℓ) := by
    rw [← Nat.card_eq_fintype_card, natCard_submodule_eq_pow, A.finrank_subspace]
  have hcard_E' : Fintype.card {x : A.subspace (Fin.last ℓ) // (x : V) ∈ E} =
      Fintype.card F ^ (α (Fin.last ℓ) - schubertCodimE A b hℓ f) := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card E' = _
    rw [natCard_submodule_eq_pow, hE'_dim]
  have hcompl := Fintype.card_subtype_compl (fun x : A.subspace (Fin.last ℓ) ↦ (x : V) ∈ E)
  rw [Fintype.card_subtype] at hcompl
  have heq_f : schubertActiveFinset A b hℓ f =
      Finset.univ.filter (fun x : A.subspace (Fin.last ℓ) ↦ (x : V) ∉ E) := by
    ext x; simp [E]
  rw [heq_f, hcompl, hcard_total, hcard_E']
  have ht_le : schubertCodimE A b hℓ f ≤ α (Fin.last ℓ) := by
    rw [schubertCodimE_def, A.finrank_subspace]; exact Nat.sub_le _ _
  have hsplit : α (Fin.last ℓ) =
      (α (Fin.last ℓ) - schubertCodimE A b hℓ f) + schubertCodimE A b hℓ f :=
    (Nat.sub_add_cancel ht_le).symm
  conv_lhs => arg 1; rw [hsplit, pow_add]
  have hmul_sub : ∀ a b : ℕ, 1 ≤ b → a * b - a = a * (b - 1) := fun a b hb ↦ by
    cases b with
    | zero => omega
    | succ k => simp [Nat.mul_add]
  exact hmul_sub _ _ (Nat.one_le_pow _ _ Fintype.card_pos)

private lemma card_schubertActiveFinset_inter_penultimate [Fintype F] [FiniteDimensional F V]
    {ℓ m : ℕ} (hℓ_pos : 1 ≤ ℓ) {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α)
    (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m) (f : ⋀[F]^(m - (ℓ + 1)) V) :
    (@Finset.filter _ (fun x : A.subspace (Fin.last ℓ) ↦ (x : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩)
        (Classical.decPred _) (schubertActiveFinset A b hℓ f)).card =
      Fintype.card F ^ (α ⟨ℓ - 1, by omega⟩ - schubertCodimETrunc hℓ_pos A b hℓ f) *
        (Fintype.card F ^ schubertCodimETrunc hℓ_pos A b hℓ f - 1) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  set A₁ := A.subspace ⟨ℓ - 1, by omega⟩
  set A₂ := A.subspace (Fin.last ℓ)
  set E := schubertKernelSubspace A b hℓ f
  have hA_le : A₁ ≤ A₂ := A.mono (Fin.mk_le_mk.mpr (by omega))
  have hbij :
      (@Finset.filter _ (fun x : A₂ ↦ (x : V) ∈ A₁) (Classical.decPred _)
        (schubertActiveFinset A b hℓ f)).card =
      Fintype.card {y : A₁ // (y : V) ∉ E ⊓ A₁} := by
    rw [Fintype.card_subtype]
    refine Finset.card_bij'
      (fun x hx ↦ ⟨(x : V), ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).2⟩)
      (fun y _ ↦ ⟨(y : V), hA_le y.2⟩)
      (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Submodule.mem_inf]
        have hxE := (mem_schubertActiveFinset_iff A b hℓ f x).mp
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).1
        exact fun h ↦ hxE h.1)
      (fun y hy ↦ by
        rw [@Finset.mem_filter _ _ (Classical.decPred _)]
        have hyE := (Finset.mem_filter.mp hy).2
        refine ⟨(mem_schubertActiveFinset_iff A b hℓ f _).mpr ?_, y.2⟩
        intro hmem; exact hyE ⟨hmem, y.2⟩)
      (fun _ _ ↦ Subtype.ext rfl) (fun _ _ ↦ Subtype.ext rfl)
  set E₁ := (E ⊓ A₁).comap A₁.subtype
  have hE₁_dim : Module.finrank F E₁ =
      α ⟨ℓ - 1, by omega⟩ - schubertCodimETrunc hℓ_pos A b hℓ f := by
    rw [schubertCodimETrunc_def, A.finrank_subspace]
    have h1 := (Submodule.comapSubtypeEquivOfLe (inf_le_right : E ⊓ A₁ ≤ A₁)).finrank_eq
    have h2 : Module.finrank F ↥(E ⊓ A₁) ≤ Module.finrank F A₁ :=
      Submodule.finrank_mono inf_le_right
    rw [A.finrank_subspace] at h2
    have h1' : Module.finrank F E₁ = Module.finrank F ↥(E ⊓ A₁) := by simpa [E₁] using h1
    rw [h1', Nat.sub_sub_self h2]
  have hcard_A₁ : Fintype.card A₁ = Fintype.card F ^ α ⟨ℓ - 1, by omega⟩ := by
    rw [← Nat.card_eq_fintype_card, natCard_submodule_eq_pow, A.finrank_subspace]
  have hcard_E₁ : Fintype.card {y : A₁ // (y : V) ∈ E ⊓ A₁} =
      Fintype.card F ^ (α ⟨ℓ - 1, by omega⟩ - schubertCodimETrunc hℓ_pos A b hℓ f) := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card E₁ = _
    rw [natCard_submodule_eq_pow, hE₁_dim]
  rw [hbij, Fintype.card_subtype_compl, hcard_A₁, hcard_E₁]
  have ht'_le : schubertCodimETrunc hℓ_pos A b hℓ f ≤ α ⟨ℓ - 1, by omega⟩ := by
    rw [schubertCodimETrunc_def, A.finrank_subspace]; exact Nat.sub_le _ _
  have hsplit : α ⟨ℓ - 1, by omega⟩ =
      (α ⟨ℓ - 1, by omega⟩ - schubertCodimETrunc hℓ_pos A b hℓ f) +
        schubertCodimETrunc hℓ_pos A b hℓ f :=
    (Nat.sub_add_cancel ht'_le).symm
  conv_lhs => arg 1; rw [hsplit, pow_add]
  have hmul_sub : ∀ a b : ℕ, 1 ≤ b → a * b - a = a * (b - 1) := fun a b hb ↦ by
    cases b with
    | zero => omega
    | succ k => simp [Nat.mul_add]
  exact hmul_sub _ _ (Nat.one_le_pow _ _ Fintype.card_pos)

private lemma le_sub_mul_pow_sub_one (q t t' a₁ a₂ : ℕ) (hq : 2 ≤ q) (ht : 1 ≤ t)
    (ht_le : t ≤ a₂) (ht'_le : t' ≤ a₁) (ha : a₁ + 1 ≤ a₂) :
    q ^ (a₁ - t') * (q ^ t' - 1) ≤ q ^ (a₂ - t) * (q ^ t - 1) := by
  have hq_pos : 0 < q := by omega
  have h1 : q ^ (a₁ - t') * (q ^ t' - 1) ≤ q ^ a₁ := by
    calc q ^ (a₁ - t') * (q ^ t' - 1)
        ≤ q ^ (a₁ - t') * q ^ t' := Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
      _ = q ^ a₁ := by rw [← pow_add, Nat.sub_add_cancel ht'_le]
  have h2 : q ^ (a₂ - 1) ≤ q ^ (a₂ - t) * (q ^ t - 1) := by
    have hpow : q ^ (a₂ - 1) = q ^ (a₂ - t) * q ^ (t - 1) := by
      rw [← pow_add]; congr 1; omega
    have hqt : q ^ (t - 1) ≤ q ^ t - 1 := by
      have hmul : 2 * q ^ (t - 1) ≤ q ^ t := by
        calc 2 * q ^ (t - 1)
            ≤ q * q ^ (t - 1) := Nat.mul_le_mul_right _ hq
          _ = q ^ t := by rw [← pow_succ']; congr 1; omega
      have hpos : 1 ≤ q ^ (t - 1) := Nat.one_le_pow _ _ hq_pos
      omega
    rw [hpow]; exact Nat.mul_le_mul_left _ hqt
  exact h1.trans ((Nat.pow_le_pow_right hq_pos (by omega : a₁ ≤ a₂ - 1)).trans h2)

private lemma weight_rhs_identity (q t t' a₁ a₂ : ℕ) (_ht : 1 ≤ t)
    (ht_le : t ≤ a₂) (ht'_le : t' ≤ a₁) :
    ((q : ℤ) ^ t - 1) * ((q : ℤ) ^ (a₂ - t) * ((q : ℤ) ^ t - 1) -
        (q : ℤ) ^ (a₁ - t') * ((q : ℤ) ^ t' - 1)) +
      ((q : ℤ) - 1) * ((q : ℤ) ^ (a₁ - t') * ((q : ℤ) ^ t' - 1)) =
    ((q : ℤ) - 1) * ((q : ℤ) ^ t - 1) * (q : ℤ) ^ (a₂ - 1) +
      ((q : ℤ) ^ (t - 1) - 1) *
        (((q : ℤ) ^ t - 1) * (q : ℤ) ^ (a₂ - t) -
          (q : ℤ) ^ (a₁ + 1 - t') * ((q : ℤ) ^ t' - 1)) := by
  have hp1 : (q : ℤ) ^ (a₂ - 1) = (q : ℤ) ^ (a₂ - t) * (q : ℤ) ^ (t - 1) := by
    rw [← pow_add]; congr 1; omega
  have hp2 : (q : ℤ) ^ (a₁ + 1 - t') = (q : ℤ) ^ (a₁ - t') * (q : ℤ) := by
    rw [← pow_succ]; congr 1; omega
  have hp3 : (q : ℤ) ^ t = (q : ℤ) ^ (t - 1) * (q : ℤ) := by
    rw [← pow_succ]; congr 1; omega
  rw [hp1, hp2, hp3]
  ring

private lemma weight_rhs_diff_nonneg (q t t' a₁ a₂ : ℕ) (hq : 2 ≤ q) (_ht : 1 ≤ t)
    (htt' : t' ≤ t) (ht_le : t ≤ a₂) (ht'_le : t' ≤ a₁) (ha : a₁ + 1 ≤ a₂) :
    (0 : ℤ) ≤ ((q : ℤ) ^ t - 1) * (q : ℤ) ^ (a₂ - t) -
      (q : ℤ) ^ (a₁ + 1 - t') * ((q : ℤ) ^ t' - 1) := by
  have hq_pos : 0 < q := by omega
  by_cases hta : t ≤ a₁ + 1
  · have heq :
        ((q : ℤ) ^ t - 1) * (q : ℤ) ^ (a₂ - t) - (q : ℤ) ^ (a₁ + 1 - t') * ((q : ℤ) ^ t' - 1) =
        ((q : ℤ) ^ t - 1) * ((q : ℤ) ^ (a₂ - t) - (q : ℤ) ^ (a₁ + 1 - t)) +
          (q : ℤ) ^ (a₁ + 1 - t) * ((q : ℤ) ^ (t - t') - 1) := by
      have hp1 : (q : ℤ) ^ (a₁ + 1 - t) * (q : ℤ) ^ t = (q : ℤ) ^ (a₁ + 1 - t') * (q : ℤ) ^ t' := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hp2 : (q : ℤ) ^ (a₁ + 1 - t) * (q : ℤ) ^ (t - t') = (q : ℤ) ^ (a₁ + 1 - t') := by
        rw [← pow_add]; congr 1; omega
      linear_combination hp1 - hp2
    rw [heq]
    refine add_nonneg (mul_nonneg (sub_nonneg.mpr ?_) (sub_nonneg.mpr ?_))
      (mul_nonneg (pow_nonneg (by omega) _) (sub_nonneg.mpr ?_))
    · exact_mod_cast Nat.one_le_pow t q hq_pos
    · exact_mod_cast Nat.pow_le_pow_right hq_pos (by omega)
    · exact_mod_cast Nat.one_le_pow (t - t') q hq_pos
  · have hlt : q ^ (a₁ + 1 - t') * (q ^ t' - 1) < (q ^ t - 1) * q ^ (a₂ - t) := by
      have h1 : q ^ (a₁ + 1 - t') * (q ^ t' - 1) < q ^ (a₁ + 1) := by
        have hp : q ^ (a₁ + 1 - t') * q ^ t' = q ^ (a₁ + 1) := by
          rw [← pow_add]; congr 1; omega
        have hmul : q ^ (a₁ + 1 - t') * (q ^ t' - 1) = q ^ (a₁ + 1) - q ^ (a₁ + 1 - t') := by
          rw [Nat.mul_sub_left_distrib, mul_one, hp]
        have hpos1 : 1 ≤ q ^ (a₁ + 1 - t') := Nat.one_le_pow _ _ hq_pos
        have hpow_le1 : q ^ (a₁ + 1 - t') ≤ q ^ (a₁ + 1) :=
          Nat.pow_le_pow_right hq_pos (by omega)
        omega
      have h2 : q ^ (a₁ + 1) ≤ (q ^ t - 1) * q ^ (a₂ - t) := by
        have h1' : 2 * q ^ (a₁ + 1) ≤ q ^ t := by
          calc 2 * q ^ (a₁ + 1)
              ≤ q * q ^ (a₁ + 1) := Nat.mul_le_mul_right _ hq
            _ = q ^ (a₁ + 2) := by rw [← pow_succ']
            _ ≤ q ^ t := Nat.pow_le_pow_right hq_pos (by omega)
        have h2' : q ^ (a₁ + 1) ≤ q ^ t - 1 := by
          have : 2 ≤ q ^ (a₁ + 1) := le_trans hq (Nat.le_self_pow (by omega) q)
          omega
        calc q ^ (a₁ + 1)
            ≤ q ^ t - 1 := h2'
          _ = (q ^ t - 1) * 1 := (mul_one _).symm
          _ ≤ (q ^ t - 1) * q ^ (a₂ - t) :=
              Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hq_pos)
      exact lt_of_lt_of_le h1 h2
    have hlt_z : ((q ^ (a₁ + 1 - t') * (q ^ t' - 1) : ℕ) : ℤ) <
        (((q ^ t - 1) * q ^ (a₂ - t) : ℕ) : ℤ) := Int.ofNat_lt.mpr hlt
    push_cast [Nat.cast_sub (Nat.one_le_pow t q hq_pos),
      Nat.cast_sub (Nat.one_le_pow t' q hq_pos)] at hlt_z
    linarith

private lemma weight_rhs_diff_eq_zero_iff (q t t' a₁ a₂ : ℕ) (hq : 2 ≤ q) (ht2 : 2 ≤ t)
    (htt' : t' ≤ t) (ht_le : t ≤ a₂) (ht'_le : t' ≤ a₁) (ha : a₁ + 1 ≤ a₂) :
    ((q : ℤ) ^ t - 1) * (q : ℤ) ^ (a₂ - t) - (q : ℤ) ^ (a₁ + 1 - t') * ((q : ℤ) ^ t' - 1) = 0 ↔
      t' = t ∧ a₂ = a₁ + 1 := by
  have hq_pos : 0 < q := by omega
  refine ⟨fun h0 ↦ ?_, fun ⟨htt, haa⟩ ↦ ?_⟩
  · have hta : t ≤ a₁ + 1 := by
      by_contra hnot
      have h1 : q ^ (a₁ + 1 - t') * (q ^ t' - 1) < (q ^ t - 1) * q ^ (a₂ - t) := by
        have hsub : q ^ (a₁ + 1 - t') * (q ^ t' - 1) < q ^ (a₁ + 1) := by
          have hp : q ^ (a₁ + 1 - t') * q ^ t' = q ^ (a₁ + 1) := by
            rw [← pow_add]; congr 1; omega
          have hmul : q ^ (a₁ + 1 - t') * (q ^ t' - 1) = q ^ (a₁ + 1) - q ^ (a₁ + 1 - t') := by
            rw [Nat.mul_sub_left_distrib, mul_one, hp]
          have hpos1 : 1 ≤ q ^ (a₁ + 1 - t') := Nat.one_le_pow _ _ hq_pos
          have hpow_le1 : q ^ (a₁ + 1 - t') ≤ q ^ (a₁ + 1) :=
            Nat.pow_le_pow_right hq_pos (by omega)
          omega
        have h2 : q ^ (a₁ + 1) ≤ (q ^ t - 1) * q ^ (a₂ - t) := by
          have h1' : 2 * q ^ (a₁ + 1) ≤ q ^ t := by
            calc 2 * q ^ (a₁ + 1)
                ≤ q * q ^ (a₁ + 1) := Nat.mul_le_mul_right _ hq
              _ = q ^ (a₁ + 2) := by rw [← pow_succ']
              _ ≤ q ^ t := Nat.pow_le_pow_right hq_pos (by omega)
          have h2' : q ^ (a₁ + 1) ≤ q ^ t - 1 := by
            have : 2 ≤ q ^ (a₁ + 1) := le_trans hq (Nat.le_self_pow (by omega) q)
            omega
          calc q ^ (a₁ + 1)
              ≤ q ^ t - 1 := h2'
            _ = (q ^ t - 1) * 1 := (mul_one _).symm
            _ ≤ (q ^ t - 1) * q ^ (a₂ - t) :=
                Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hq_pos)
        exact lt_of_lt_of_le hsub h2
      have hlt_z : ((q ^ (a₁ + 1 - t') * (q ^ t' - 1) : ℕ) : ℤ) <
          (((q ^ t - 1) * q ^ (a₂ - t) : ℕ) : ℤ) := Int.ofNat_lt.mpr h1
      push_cast [Nat.cast_sub (Nat.one_le_pow t q hq_pos),
        Nat.cast_sub (Nat.one_le_pow t' q hq_pos)] at hlt_z
      linarith
    have heq :
        ((q : ℤ) ^ t - 1) * (q : ℤ) ^ (a₂ - t) - (q : ℤ) ^ (a₁ + 1 - t') * ((q : ℤ) ^ t' - 1) =
        ((q : ℤ) ^ t - 1) * ((q : ℤ) ^ (a₂ - t) - (q : ℤ) ^ (a₁ + 1 - t)) +
          (q : ℤ) ^ (a₁ + 1 - t) * ((q : ℤ) ^ (t - t') - 1) := by
      have hp1 : (q : ℤ) ^ (a₁ + 1 - t) * (q : ℤ) ^ t = (q : ℤ) ^ (a₁ + 1 - t') * (q : ℤ) ^ t' := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hp2 : (q : ℤ) ^ (a₁ + 1 - t) * (q : ℤ) ^ (t - t') = (q : ℤ) ^ (a₁ + 1 - t') := by
        rw [← pow_add]; congr 1; omega
      linear_combination hp1 - hp2
    rw [heq] at h0
    have ha_nn : (0 : ℤ) ≤ ((q : ℤ) ^ t - 1) * ((q : ℤ) ^ (a₂ - t) - (q : ℤ) ^ (a₁ + 1 - t)) :=
      mul_nonneg (sub_nonneg.mpr (by exact_mod_cast Nat.one_le_pow t q hq_pos))
        (sub_nonneg.mpr (by exact_mod_cast Nat.pow_le_pow_right hq_pos (by omega)))
    have hb_nn : (0 : ℤ) ≤ (q : ℤ) ^ (a₁ + 1 - t) * ((q : ℤ) ^ (t - t') - 1) :=
      mul_nonneg (pow_nonneg (by omega) _)
        (sub_nonneg.mpr (by exact_mod_cast Nat.one_le_pow (t - t') q hq_pos))
    have ha_0 : ((q : ℤ) ^ t - 1) * ((q : ℤ) ^ (a₂ - t) - (q : ℤ) ^ (a₁ + 1 - t)) = 0 :=
      le_antisymm (by linarith) ha_nn
    have hb_0 : (q : ℤ) ^ (a₁ + 1 - t) * ((q : ℤ) ^ (t - t') - 1) = 0 :=
      le_antisymm (by linarith) hb_nn
    have hqt_ne : (q : ℤ) ^ t - 1 ≠ 0 := by
      have : (2 : ℤ) ≤ (q : ℤ) ^ t := by exact_mod_cast le_trans hq (Nat.le_self_pow (by omega) q)
      omega
    have hpow1 : (q : ℤ) ^ (a₂ - t) = (q : ℤ) ^ (a₁ + 1 - t) :=
      sub_eq_zero.mp ((mul_eq_zero.mp ha_0).resolve_left hqt_ne)
    have hnat1 : a₂ - t = a₁ + 1 - t := Nat.pow_right_injective hq (Int.ofNat.inj hpow1)
    have hpow2 : (q : ℤ) ^ (t - t') = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hb_0).resolve_left (pow_ne_zero _ (by omega)))
    have hnat2 : t - t' = 0 := Nat.pow_right_injective hq (by simpa using Int.ofNat.inj hpow2)
    exact ⟨by omega, by omega⟩
  · subst htt haa; ring

private lemma minimumDistance_and_step [Fintype F] [DecidableEq F] [FiniteDimensional F V] :
    ∀ (ℓ : ℕ) {m : ℕ} {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α)
      (b : Module.Basis (Fin m) F V) {f : ⋀[F]^(m - (ℓ + 1)) V},
      schubertEval A b α.le_of_dimensionSeq f ≠ 0 →
        Fintype.card F ^ α.delta ≤ hammingNorm (schubertEval A b α.le_of_dimensionSeq f) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro m α A b f hf
    have hdimV : Module.finrank F V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    have hm1 : 1 ≤ m := α.le_of_dimensionSeq
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · have hα0 : α 0 = 1 := le_antisymm (α.le_m 0) (α.pos 0)
      have hdelta : α.delta = 0 := by simp [DimensionSeq.delta_def, hα0]
      rw [hdelta, pow_zero]
      exact Nat.one_le_iff_ne_zero.mpr (hammingNorm_ne_zero_iff.mpr hf)
    · have hf_ne : f ≠ 0 := fun h0 ↦ hf (by simp [h0])
      have hdec : IsDecomposable f :=
        isDecomposable_of_succ_eq_finrank (by omega) hf_ne
      have hnot_le : ¬ (A.subspace 0 ≤ annihilatorSubspace f) := fun hle ↦ by
        apply hf; ext L; rw [schubertEval_apply, Pi.zero_apply,
          evalOnBasis_pluckerRep_eq_zero_iff_of_isDecomposable b _ hdec L.1]
        have hL0 : L.1.submodule ≤ A.subspace 0 := le_last_of_mem_schubertVariety L.2 le_rfl
        have hinf : annihilatorSubspace f ⊓ L.1.submodule = L.1.submodule :=
          inf_eq_right.mpr (hL0.trans hle)
        rw [hinf]
        intro hbot
        have h0 : Module.finrank F L.1.submodule = 0 := by rw [hbot, finrank_bot]
        rw [L.1.finrank_submodule] at h0; omega
      have hinf_dim : Module.finrank F ↥(annihilatorSubspace f ⊓ A.subspace 0) = α 0 - 1 := by
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq (annihilatorSubspace f) (A.subspace 0)
        have hsup_eq : annihilatorSubspace f ⊔ A.subspace 0 = ⊤ := by
          refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
          have hlt : Module.finrank F (annihilatorSubspace f) <
              Module.finrank F ↥(annihilatorSubspace f ⊔ A.subspace 0) :=
            Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun heq ↦
              hnot_le (heq ▸ le_sup_right))
          rw [hdec.finrank_annihilatorSubspace] at hlt
          omega
        rw [hsup_eq, finrank_top, hdimV, hdec.finrank_annihilatorSubspace,
          A.finrank_subspace] at hmod
        have := α.pos 0; omega
      have hschub : IsSchubertDecomposable A f := (isSchubertDecomposable_iff A f).mpr
        ⟨hdec, fun p _ ↦ by
          have hp0 : p = 0 := Fin.ext (by omega)
          subst hp0; exact hinf_dim⟩
      exact (hammingNorm_schubertEval_of_isSchubertDecomposable A b _ hschub).ge
  | succ ℓ ih =>
    intro m α A b f hf
    classical
    set q := Fintype.card F
    have hq : 2 ≤ q := Fintype.one_lt_card
    have hℓ_pos : 1 ≤ ℓ + 1 := by omega
    have hℓ_le : ℓ + 1 ≤ m := by have := α.le_of_dimensionSeq; omega
    set t := schubertCodimE A b hℓ_le f
    set t' := schubertCodimETrunc hℓ_pos A b hℓ_le f
    set Fset := schubertActiveFinset A b hℓ_le f
    have ht1 : 1 ≤ t := one_le_schubertCodimE_of_schubertEval_ne_zero A b hℓ_le hf
    have htt' : t' ≤ t := schubertCodimETrunc_le_schubertCodimE hℓ_pos A b hℓ_le f
    have ht_le : t ≤ α (Fin.last (ℓ + 1)) := by
      change schubertCodimE A b hℓ_le f ≤ α (Fin.last (ℓ + 1))
      rw [schubertCodimE_def, A.finrank_subspace]; exact Nat.sub_le _ _
    have ht'_le : t' ≤ α ⟨ℓ, by omega⟩ := by
      change schubertCodimETrunc hℓ_pos A b hℓ_le f ≤ α ⟨ℓ, by omega⟩
      rw [schubertCodimETrunc_def, A.finrank_subspace]; exact Nat.sub_le _ _
    have ha : α ⟨ℓ, by omega⟩ + 1 ≤ α (Fin.last (ℓ + 1)) :=
      α.strictMono (Fin.mk_lt_mk.mpr (by omega))
    let F₁ := @Finset.filter _
      (fun x : A.subspace (Fin.last (ℓ + 1)) ↦ (x : V) ∉ A.subspace ⟨ℓ, by omega⟩)
      (Classical.decPred _) Fset
    let F₂ := @Finset.filter _
      (fun x : A.subspace (Fin.last (ℓ + 1)) ↦ (x : V) ∈ A.subspace ⟨ℓ, by omega⟩)
      (Classical.decPred _) Fset
    have hF_split : F₁.card + F₂.card = Fset.card := by
      have h1 := @Finset.card_filter_add_card_filter_not _ Fset
        (fun x : A.subspace (Fin.last (ℓ + 1)) ↦
          (x : V) ∈ A.subspace ⟨ℓ, by omega⟩) (Classical.decPred _)
        (Classical.decPred _)
      have hF₁_eq : F₁.card = (@Finset.filter _ (fun x : A.subspace (Fin.last (ℓ + 1)) ↦
          ¬ ((x : V) ∈ A.subspace ⟨ℓ, by omega⟩)) (Classical.decPred _) Fset).card := by
        congr 2
      rw [hF₁_eq, add_comm]
      simpa [F₂] using h1
    have hF_card : Fset.card = q ^ (α (Fin.last (ℓ + 1)) - t) * (q ^ t - 1) :=
      card_schubertActiveFinset A b hℓ_le f
    have hF₂_card : F₂.card = q ^ (α ⟨ℓ, by omega⟩ - t') * (q ^ t' - 1) := by
      simpa [F₂, Fset, q, t'] using card_schubertActiveFinset_inter_penultimate hℓ_pos A b hℓ_le f
    have hF₁_card : F₁.card = Fset.card - F₂.card := by omega
    have hmin_x : ∀ x ∈ Fset,
        q ^ α.truncate.delta ≤
          hammingNorm (schubertEval (partialFlagTruncate A) b hℓ_le (wedgeTruncate α f x)) :=
            fun x hx ↦ by
      have hxE := (mem_schubertActiveFinset_iff A b hℓ_le f x).mp hx
      refine ih (partialFlagTruncate A) b fun h0 ↦ hxE ?_
      rw [mem_schubertKernelSubspace_iff]
      exact ⟨x.2, by simpa [wedgeTruncate_def] using h0⟩
    have hsum₁ : F₁.card * q ^ α.truncate.delta ≤
        ∑ x ∈ F₁,
          hammingNorm (schubertEval (partialFlagTruncate A) b hℓ_le (wedgeTruncate α f x)) := by
      calc F₁.card * q ^ α.truncate.delta
          = ∑ _ ∈ F₁, q ^ α.truncate.delta := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ F₁,
          hammingNorm (schubertEval (partialFlagTruncate A) b hℓ_le (wedgeTruncate α f x)) :=
            Finset.sum_le_sum fun x hx ↦
              hmin_x x ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).1
    have hsum₂ : F₂.card * q ^ α.truncate.delta ≤
        ∑ x ∈ F₂,
          hammingNorm (schubertEval (partialFlagTruncate A) b hℓ_le (wedgeTruncate α f x)) := by
      calc F₂.card * q ^ α.truncate.delta
          = ∑ _ ∈ F₂, q ^ α.truncate.delta := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ F₂,
          hammingNorm (schubertEval (partialFlagTruncate A) b hℓ_le (wedgeTruncate α f x)) :=
            Finset.sum_le_sum fun x hx ↦
              hmin_x x ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).1
    have hineq := hammingNorm_schubertEval_ineq hℓ_pos A b hℓ_le f
    dsimp only at hineq
    have hcomb :
        ((q ^ t - 1) * F₁.card + (q - 1) * F₂.card) * q ^ α.truncate.delta ≤
          (q - 1) * (q ^ t - 1) * q ^ (ℓ + 1) *
            hammingNorm (schubertEval A b α.le_of_dimensionSeq f) := by
      have hs1 : @Finset.filter _
        (fun x : A.subspace (Fin.last (ℓ + 1)) ↦ (x : V) ∉ A.subspace ⟨ℓ + 1 - 1, by omega⟩)
          (Classical.decPred _) (schubertActiveFinset A b hℓ_le f) = F₁ := by
        ext x; simp [F₁, Fset]
      have hs2 : @Finset.filter _
        (fun x : A.subspace (Fin.last (ℓ + 1)) ↦ (x : V) ∈ A.subspace ⟨ℓ + 1 - 1, by omega⟩)
          (Classical.decPred _) (schubertActiveFinset A b hℓ_le f) = F₂ := by
        ext x; simp [F₂, Fset]
      rw [hs1, hs2] at hineq
      calc ((q ^ t - 1) * F₁.card + (q - 1) * F₂.card) * q ^ α.truncate.delta
          = (q ^ t - 1) * (F₁.card * q ^ α.truncate.delta) +
              (q - 1) * (F₂.card * q ^ α.truncate.delta) := by ring
        _ ≤ (q ^ t - 1) *
              (∑ x ∈ F₁,
                hammingNorm (schubertEval (partialFlagTruncate A) b hℓ_le (wedgeTruncate α f x))) +
            (q - 1) *
              (∑ x ∈ F₂,
                hammingNorm (schubertEval (partialFlagTruncate A) b hℓ_le (wedgeTruncate α f x))) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hsum₁) (Nat.mul_le_mul_left _ hsum₂)
        _ ≤ (q - 1) * (q ^ t - 1) * q ^ (ℓ + 1) *
              hammingNorm (schubertEval A b α.le_of_dimensionSeq f) := hineq
    have hlow : (q - 1) * (q ^ t - 1) * q ^ (α (Fin.last (ℓ + 1)) - 1) ≤
        (q ^ t - 1) * F₁.card + (q - 1) * F₂.card := by
      have hid := weight_rhs_identity q t t' (α ⟨ℓ, by omega⟩) (α (Fin.last (ℓ + 1)))
        ht1 ht_le ht'_le
      have hdiff := weight_rhs_diff_nonneg q t t' (α ⟨ℓ, by omega⟩) (α (Fin.last (ℓ + 1)))
        hq ht1 htt' ht_le ht'_le ha
      have htm1' : (0 : ℤ) ≤ (q : ℤ) ^ (t - 1) - 1 :=
        sub_nonneg.mpr (by exact_mod_cast Nat.one_le_pow (t - 1) q (by omega))
      have hle_sub := le_sub_mul_pow_sub_one q t t' (α ⟨ℓ, by omega⟩) (α (Fin.last (ℓ + 1)))
        hq ht1 ht_le ht'_le ha
      have hz : ((q - 1 : ℕ) : ℤ) * ((q ^ t - 1 : ℕ) : ℤ) *
            ((q ^ (α (Fin.last (ℓ + 1)) - 1) : ℕ) : ℤ) ≤
          ((q ^ t - 1 : ℕ) : ℤ) * (F₁.card : ℤ) + ((q - 1 : ℕ) : ℤ) * (F₂.card : ℤ) := by
        rw [hF₁_card, hF_card, hF₂_card]
        push_cast [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (Nat.one_le_pow t q (by omega)),
          Nat.cast_sub (Nat.one_le_pow t' q (by omega)), Nat.cast_sub hle_sub]
        have hmul := mul_nonneg htm1' hdiff
        linarith [hid]
      exact_mod_cast hz
    have hpow_le : q ^ ((ℓ + 1) + α.delta) ≤
        q ^ ((α (Fin.last (ℓ + 1)) - 1) + α.truncate.delta) := by
      refine Nat.pow_le_pow_right (by omega) ?_
      have hdel := α.delta_eq_delta_truncate_add
      have hidx := α.index_add_one_le (Fin.last (ℓ + 1))
      dsimp at hidx
      omega
    have hden_pos : 0 < (q - 1) * (q ^ t - 1) * q ^ (ℓ + 1) := by
      have : 2 ≤ q ^ t := le_trans hq (Nat.le_self_pow (by omega) q)
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos (by omega) _)
    have hmul_le :
        (q - 1) * (q ^ t - 1) * q ^ (ℓ + 1) * q ^ α.delta ≤
          (q - 1) * (q ^ t - 1) * q ^ (ℓ + 1) *
            hammingNorm (schubertEval A b α.le_of_dimensionSeq f) := by
      calc (q - 1) * (q ^ t - 1) * q ^ (ℓ + 1) * q ^ α.delta
          = (q - 1) * (q ^ t - 1) * q ^ ((ℓ + 1) + α.delta) := by rw [pow_add]; ring
        _ ≤ (q - 1) * (q ^ t - 1) * q ^ ((α (Fin.last (ℓ + 1)) - 1) + α.truncate.delta) :=
            Nat.mul_le_mul_left _ hpow_le
        _ = ((q - 1) * (q ^ t - 1) * q ^ (α (Fin.last (ℓ + 1)) - 1)) * q ^ α.truncate.delta := by
            rw [pow_add]; ring
        _ ≤ ((q ^ t - 1) * F₁.card + (q - 1) * F₂.card) * q ^ α.truncate.delta :=
            Nat.mul_le_mul_right _ hlow
        _ ≤ (q - 1) * (q ^ t - 1) * q ^ (ℓ + 1) *
              hammingNorm (schubertEval A b α.le_of_dimensionSeq f) := hcomb
    exact Nat.le_of_mul_le_mul_left hmul_le hden_pos

/-- **Theorem 2.5 (minimum distance)** (`minimum_weight_codewords`, Ghorpade–Singh [Thm. 4.1]):
every nonzero codeword of the Schubert code $C_\alpha(\ell, m)$ has Hamming weight at least
$q^{\delta(\alpha)}$. -/
theorem minimumDistance_schubertCode [Fintype F] [DecidableEq F] [FiniteDimensional F V]
    {ℓ m : ℕ} {α : DimensionSeq ℓ m} (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
    (hℓ : ℓ ≤ m) {c : schubertVariety A → F} (hc : c ∈ schubertCode A b hℓ) (hc0 : c ≠ 0) :
    Fintype.card F ^ α.delta ≤ hammingNorm c := by
  rw [schubertCode_def] at hc
  rcases LinearMap.mem_range.mp hc with ⟨f, rfl⟩
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
  · have hsub : Subsingleton (Grassmannian F 0 V) := Grassmannian.subsingleton_zero
    have h1 : 1 ≤ hammingNorm (schubertEval A b hℓ f) :=
      Nat.one_le_iff_ne_zero.mpr (hammingNorm_ne_zero_iff.mpr hc0)
    have hdelta : α.delta = 0 := by simp [DimensionSeq.delta_def]
    rwa [hdelta, pow_zero]
  · obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, (Nat.sub_add_cancel hℓ_pos).symm⟩
    exact minimumDistance_and_step ℓ' A b hc0

/-- **Theorem 2.5 (minimum-distance attainment)** (`minimum_weight_codewords`, Ghorpade–Singh
[Thm. 4.1]): the Schubert code $C_\alpha(\ell, m)$ contains a nonzero codeword of Hamming weight
$q^{\delta(\alpha)}$. -/
theorem exists_minimum_weight_schubertCode [Fintype F] [DecidableEq F]
    [FiniteDimensional F V] {ℓ m : ℕ} {α : DimensionSeq ℓ m}
    (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m) :
    ∃ c ∈ schubertCode A b hℓ, c ≠ 0 ∧ hammingNorm c = Fintype.card F ^ α.delta := by
  have hdim : Module.finrank F V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  obtain ⟨f, hf⟩ := exists_isSchubertDecomposable hdim A
  have hwt := hammingNorm_schubertEval_of_isSchubertDecomposable A b hℓ hf
  refine ⟨schubertEval A b hℓ f, ?_, ?_, hwt⟩
  · rw [schubertCode_def]; exact LinearMap.mem_range_self _ _
  · rw [← hammingNorm_ne_zero_iff, hwt]
    exact pow_ne_zero _ Fintype.card_pos.ne'

/-- **Theorem 2.5 (inductive structure)** (`minimum_weight_codewords`, Ghorpade–Singh [Thm. 4.1])
and **Remark 2.6** (`theta_2`): if $\ell + 1 \ge 2$ and $f \in \bigwedge^{m - (\ell + 1)} V$
produces a minimum-weight codeword $c_f \in C_\alpha(\ell + 1, m)$ of weight $q^{\delta(\alpha)}$,
then:
1. $c_{f \wedge x} \in C_{\alpha'}(\ell, m)$ has minimum weight $q^{\delta(\alpha')}$ for every
   $x \in F$;
2. either $(t = 1 \wedge t' = 0)$ or $(t' = t \ge 2 \wedge \alpha_{\ell+1} = \alpha_\ell + 1)$;
3. $\theta_2 = |\{L \in W_\alpha(f) : L \subseteq A_\ell\}|$ satisfies
   $\theta_2 q^\ell (q^t - 1) = |F \cap A_\ell| q^{\delta(\alpha')}$. -/
theorem minimum_weight_schubertEval_properties [Fintype F] [DecidableEq F]
    [FiniteDimensional F V] {ℓ m : ℕ} (hℓ_pos : 1 ≤ ℓ) {α : DimensionSeq (ℓ + 1) m}
    (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m)
    {f : ⋀[F]^(m - (ℓ + 1)) V}
    (hmin : hammingNorm (schubertEval A b α.le_of_dimensionSeq f) = Fintype.card F ^ α.delta) :
    (∀ x ∈ schubertActiveFinset A b hℓ f,
      hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x)) =
        Fintype.card F ^ α.truncate.delta) ∧
    ((schubertCodimE A b hℓ f = 1 ∧ schubertCodimETrunc hℓ_pos A b hℓ f = 0) ∨
      (schubertCodimETrunc hℓ_pos A b hℓ f = schubertCodimE A b hℓ f ∧
        2 ≤ schubertCodimE A b hℓ f ∧
        α (Fin.last ℓ) = α ⟨ℓ - 1, by omega⟩ + 1)) ∧
    Nat.card {L : schubertSupport A b α.le_of_dimensionSeq f //
        L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩} *
      (Fintype.card F ^ ℓ * (Fintype.card F ^ schubertCodimE A b hℓ f - 1)) =
      (@Finset.filter _ (fun x : A.subspace (Fin.last ℓ) ↦ (x : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩)
        (Classical.decPred _) (schubertActiveFinset A b hℓ f)).card *
        Fintype.card F ^ α.truncate.delta := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hf : schubertEval A b α.le_of_dimensionSeq f ≠ 0 := by
    rw [← hammingNorm_ne_zero_iff, hmin]; exact pow_ne_zero _ (by omega)
  set t := schubertCodimE A b hℓ f
  set t' := schubertCodimETrunc hℓ_pos A b hℓ f
  set Fset := schubertActiveFinset A b hℓ f
  have ht1 : 1 ≤ t := one_le_schubertCodimE_of_schubertEval_ne_zero A b hℓ hf
  have htt' : t' ≤ t := schubertCodimETrunc_le_schubertCodimE hℓ_pos A b hℓ f
  have ht_le : t ≤ α (Fin.last ℓ) := by
    change schubertCodimE A b hℓ f ≤ α (Fin.last ℓ)
    rw [schubertCodimE_def, A.finrank_subspace]; exact Nat.sub_le _ _
  have ht'_le : t' ≤ α ⟨ℓ - 1, by omega⟩ := by
    change schubertCodimETrunc hℓ_pos A b hℓ f ≤ α ⟨ℓ - 1, by omega⟩
    rw [schubertCodimETrunc_def, A.finrank_subspace]; exact Nat.sub_le _ _
  have ha : α ⟨ℓ - 1, by omega⟩ + 1 ≤ α (Fin.last ℓ) :=
    α.strictMono (Fin.mk_lt_mk.mpr (by omega))
  let F₁ := @Finset.filter _
    (fun x : A.subspace (Fin.last ℓ) ↦ (x : V) ∉ A.subspace ⟨ℓ - 1, by omega⟩)
    (Classical.decPred _) Fset
  let F₂ := @Finset.filter _
    (fun x : A.subspace (Fin.last ℓ) ↦ (x : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩)
    (Classical.decPred _) Fset
  have hF_split : F₁.card + F₂.card = Fset.card := by
    have h1 := @Finset.card_filter_add_card_filter_not _ Fset
      (fun x : A.subspace (Fin.last ℓ) ↦
        (x : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩) (Classical.decPred _)
      (Classical.decPred _)
    have hF₁_eq : F₁.card = (@Finset.filter _ (fun x : A.subspace (Fin.last ℓ) ↦
        ¬ ((x : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩)) (Classical.decPred _) Fset).card := by
      congr 2
    rw [hF₁_eq, add_comm]
    simpa [F₂] using h1
  have hF_card : Fset.card = q ^ (α (Fin.last ℓ) - t) * (q ^ t - 1) :=
    card_schubertActiveFinset A b hℓ f
  have hF₂_card : F₂.card = q ^ (α ⟨ℓ - 1, by omega⟩ - t') * (q ^ t' - 1) := by
    simpa [F₂, Fset, q, t'] using card_schubertActiveFinset_inter_penultimate hℓ_pos A b hℓ f
  have hF₁_card : F₁.card = Fset.card - F₂.card := by omega
  have hmin_x : ∀ x ∈ Fset,
      q ^ α.truncate.delta ≤
        hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x)) :=
          fun x hx ↦ by
    have hxE := (mem_schubertActiveFinset_iff A b hℓ f x).mp hx
    refine minimumDistance_schubertCode (partialFlagTruncate A) b hℓ ?_ fun h0 ↦ hxE <|
      (mem_schubertKernelSubspace_iff A b hℓ f x).mpr ⟨x.2, by simpa [wedgeTruncate_def] using h0⟩
    rw [schubertCode_def]; exact LinearMap.mem_range_self _ _
  have hsum₁ : F₁.card * q ^ α.truncate.delta ≤
      ∑ x ∈ F₁, hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x)) := by
    calc F₁.card * q ^ α.truncate.delta
        = ∑ _ ∈ F₁, q ^ α.truncate.delta := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ F₁, hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x)) :=
          Finset.sum_le_sum fun x hx ↦
            hmin_x x ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).1
  have hsum₂ : F₂.card * q ^ α.truncate.delta ≤
      ∑ x ∈ F₂, hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x)) := by
    calc F₂.card * q ^ α.truncate.delta
        = ∑ _ ∈ F₂, q ^ α.truncate.delta := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ F₂, hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x)) :=
          Finset.sum_le_sum fun x hx ↦
            hmin_x x ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).1
  have hineq := hammingNorm_schubertEval_ineq hℓ_pos A b hℓ f
  dsimp only at hineq
  rw [hmin] at hineq
  have hpow_le : q ^ (ℓ + α.delta) ≤ q ^ ((α (Fin.last ℓ) - 1) + α.truncate.delta) := by
    refine Nat.pow_le_pow_right (by omega) ?_
    have hdel := α.delta_eq_delta_truncate_add
    have hidx := α.index_add_one_le (Fin.last ℓ)
    dsimp at hidx
    omega
  have hid := weight_rhs_identity q t t' (α ⟨ℓ - 1, by omega⟩) (α (Fin.last ℓ))
    ht1 ht_le ht'_le
  have hdiff := weight_rhs_diff_nonneg q t t' (α ⟨ℓ - 1, by omega⟩) (α (Fin.last ℓ))
    hq ht1 htt' ht_le ht'_le ha
  have hle_sub := le_sub_mul_pow_sub_one q t t' (α ⟨ℓ - 1, by omega⟩) (α (Fin.last ℓ))
    hq ht1 ht_le ht'_le ha
  have htm1_nn : (0 : ℤ) ≤ (q : ℤ) ^ (t - 1) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast Nat.one_le_pow (t - 1) q (by omega))
  have hlow : (q - 1) * (q ^ t - 1) * q ^ (α (Fin.last ℓ) - 1) ≤
      (q ^ t - 1) * F₁.card + (q - 1) * F₂.card := by
    have hz : ((q - 1 : ℕ) : ℤ) * ((q ^ t - 1 : ℕ) : ℤ) *
          ((q ^ (α (Fin.last ℓ) - 1) : ℕ) : ℤ) ≤
        ((q ^ t - 1 : ℕ) : ℤ) * (F₁.card : ℤ) + ((q - 1 : ℕ) : ℤ) * (F₂.card : ℤ) := by
      rw [hF₁_card, hF_card, hF₂_card]
      push_cast [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (Nat.one_le_pow t q (by omega)),
        Nat.cast_sub (Nat.one_le_pow t' q (by omega)), Nat.cast_sub hle_sub]
      have hmul := mul_nonneg htm1_nn hdiff
      linarith [hid]
    exact_mod_cast hz
  have hchain1 :
      (q - 1) * (q ^ t - 1) * q ^ (ℓ + α.delta) ≤
        ((q ^ t - 1) * F₁.card + (q - 1) * F₂.card) * q ^ α.truncate.delta := by
    calc (q - 1) * (q ^ t - 1) * q ^ (ℓ + α.delta)
        ≤ (q - 1) * (q ^ t - 1) * q ^ ((α (Fin.last ℓ) - 1) + α.truncate.delta) :=
          Nat.mul_le_mul_left _ hpow_le
      _ = ((q - 1) * (q ^ t - 1) * q ^ (α (Fin.last ℓ) - 1)) * q ^ α.truncate.delta := by
          rw [pow_add]; ring
      _ ≤ ((q ^ t - 1) * F₁.card + (q - 1) * F₂.card) * q ^ α.truncate.delta :=
          Nat.mul_le_mul_right _ hlow
  have hchain2 :
      ((q ^ t - 1) * F₁.card + (q - 1) * F₂.card) * q ^ α.truncate.delta ≤
        (q - 1) * (q ^ t - 1) * q ^ (ℓ + α.delta) := by
    calc ((q ^ t - 1) * F₁.card + (q - 1) * F₂.card) * q ^ α.truncate.delta
        = (q ^ t - 1) * (F₁.card * q ^ α.truncate.delta) +
            (q - 1) * (F₂.card * q ^ α.truncate.delta) := by ring
      _ ≤ (q ^ t - 1) *
            (∑ x ∈ F₁,
              hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) +
          (q - 1) *
            (∑ x ∈ F₂,
              hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hsum₁) (Nat.mul_le_mul_left _ hsum₂)
      _ ≤ (q - 1) * (q ^ t - 1) * q ^ ℓ * q ^ α.delta := by
          simpa [F₁, F₂, Fset, t, q] using hineq
      _ = (q - 1) * (q ^ t - 1) * q ^ (ℓ + α.delta) := by rw [pow_add, mul_assoc]
  have heq_chain :
      ((q ^ t - 1) * F₁.card + (q - 1) * F₂.card) * q ^ α.truncate.delta =
        (q - 1) * (q ^ t - 1) * q ^ (ℓ + α.delta) := le_antisymm hchain2 hchain1
  have hqt_pos : 0 < q ^ t - 1 := by
    have : 2 ≤ q ^ t := le_trans hq (Nat.le_self_pow (by omega) q)
    omega
  have hall_min : ∀ x ∈ Fset,
      hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x)) =
        q ^ α.truncate.delta := by
    have hsum_eq_all :
        (q ^ t - 1) *
            (∑ x ∈ F₁,
              hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) +
          (q - 1) *
            (∑ x ∈ F₂,
              hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) =
          (q ^ t - 1) * (F₁.card * q ^ α.truncate.delta) +
            (q - 1) * (F₂.card * q ^ α.truncate.delta) := by
      have hup :
          (q ^ t - 1) *
              (∑ x ∈ F₁,
                hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) +
            (q - 1) *
              (∑ x ∈ F₂,
                hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) ≤
            (q ^ t - 1) * (F₁.card * q ^ α.truncate.delta) +
              (q - 1) * (F₂.card * q ^ α.truncate.delta) := by
        have hineq' :
            (q ^ t - 1) *
                (∑ x ∈ F₁,
                  hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) +
              (q - 1) *
                (∑ x ∈ F₂,
                  hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) ≤
              (q - 1) * (q ^ t - 1) * q ^ (ℓ + α.delta) := by
          calc _ ≤ (q - 1) * (q ^ t - 1) * q ^ ℓ * q ^ α.delta := by
                  simpa [F₁, F₂, Fset, t, q] using hineq
            _ = _ := by rw [pow_add, mul_assoc]
        calc _ ≤ (q - 1) * (q ^ t - 1) * q ^ (ℓ + α.delta) := hineq'
          _ = ((q ^ t - 1) * F₁.card + (q - 1) * F₂.card) * q ^ α.truncate.delta :=
              heq_chain.symm
          _ = _ := by ring
      have hlo :
          (q ^ t - 1) * (F₁.card * q ^ α.truncate.delta) +
            (q - 1) * (F₂.card * q ^ α.truncate.delta) ≤
          (q ^ t - 1) *
              (∑ x ∈ F₁,
                hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) +
            (q - 1) *
              (∑ x ∈ F₂,
                hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hsum₁) (Nat.mul_le_mul_left _ hsum₂)
      exact le_antisymm hup hlo
    have hsum₁_eq :
        (∑ x ∈ F₁, hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) =
          F₁.card * q ^ α.truncate.delta := by
      have hle1 :
          (∑ x ∈ F₁,
            hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) ≤
            F₁.card * q ^ α.truncate.delta := by
        have h1 : (q ^ t - 1) *
            (∑ x ∈ F₁,
              hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) ≤
            (q ^ t - 1) * (F₁.card * q ^ α.truncate.delta) := by
          have hmul2 := Nat.mul_le_mul_left (q - 1) hsum₂
          linarith [hsum_eq_all, hmul2]
        exact Nat.le_of_mul_le_mul_left h1 hqt_pos
      exact le_antisymm hle1 hsum₁
    have hsum₂_eq :
        (∑ x ∈ F₂, hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) =
          F₂.card * q ^ α.truncate.delta := by
      have hle2 :
          (∑ x ∈ F₂,
            hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) ≤
            F₂.card * q ^ α.truncate.delta := by
        have h2 : (q - 1) *
            (∑ x ∈ F₂,
              hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) ≤
            (q - 1) * (F₂.card * q ^ α.truncate.delta) := by
          have hmul1 := Nat.mul_le_mul_left (q ^ t - 1) hsum₁
          linarith [hsum_eq_all, hmul1]
        exact Nat.le_of_mul_le_mul_left h2 (by omega)
      exact le_antisymm hle2 hsum₂
    have h1_pt : ∀ x ∈ F₁,
        hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x)) =
          q ^ α.truncate.delta := by
      have hdiff :
          (∑ x ∈ F₁, (
            hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x)) -
            q ^ α.truncate.delta)) = 0 := by
        rw [Finset.sum_tsub_distrib _ (fun x hx ↦
          hmin_x x ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).1),
          hsum₁_eq, Finset.sum_const, smul_eq_mul, Nat.sub_self]
      intro x hx
      have h0 := (Finset.sum_eq_zero_iff.mp hdiff) x hx
      have hge := hmin_x x ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).1
      omega
    have h2_pt : ∀ x ∈ F₂,
        hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x)) =
          q ^ α.truncate.delta := by
      have hdiff :
          (∑ x ∈ F₂, (
            hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x)) -
            q ^ α.truncate.delta)) = 0 := by
        rw [Finset.sum_tsub_distrib _ (fun x hx ↦
          hmin_x x ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).1),
          hsum₂_eq, Finset.sum_const, smul_eq_mul, Nat.sub_self]
      intro x hx
      have h0 := (Finset.sum_eq_zero_iff.mp hdiff) x hx
      have hge := hmin_x x ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).1
      omega
    intro x hx
    by_cases hxA : (x : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩
    · exact h2_pt x ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hx, hxA⟩)
    · exact h1_pt x ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hx, hxA⟩)
  have hlow_eq :
      (q ^ t - 1) * F₁.card + (q - 1) * F₂.card =
        (q - 1) * (q ^ t - 1) * q ^ (α (Fin.last ℓ) - 1) := by
    have h1 :
        ((q ^ t - 1) * F₁.card + (q - 1) * F₂.card) * q ^ α.truncate.delta =
          ((q - 1) * (q ^ t - 1) * q ^ (α (Fin.last ℓ) - 1)) * q ^ α.truncate.delta := by
      have hpow_eq : q ^ (ℓ + α.delta) = q ^ ((α (Fin.last ℓ) - 1) + α.truncate.delta) := by
        refine le_antisymm hpow_le
          (Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos (by omega : 0 < q - 1) hqt_pos))
        calc (q - 1) * (q ^ t - 1) * q ^ ((α (Fin.last ℓ) - 1) + α.truncate.delta)
            = ((q - 1) * (q ^ t - 1) * q ^ (α (Fin.last ℓ) - 1)) * q ^ α.truncate.delta := by
                rw [pow_add]; ring
          _ ≤ ((q ^ t - 1) * F₁.card + (q - 1) * F₂.card) * q ^ α.truncate.delta :=
                Nat.mul_le_mul_right _ hlow
          _ = (q - 1) * (q ^ t - 1) * q ^ (ℓ + α.delta) := heq_chain
      rw [heq_chain, hpow_eq, pow_add]; ring
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (by omega) _) h1
  have hcases : (t = 1 ∧ t' = 0) ∨
      (t' = t ∧ 2 ≤ t ∧ α (Fin.last ℓ) = α ⟨ℓ - 1, by omega⟩ + 1) := by
    rcases eq_or_lt_of_le ht1 with ht_eq1 | ht_ge2
    · left
      refine ⟨ht_eq1.symm, ?_⟩
      have hA_sub_E : A.subspace ⟨ℓ - 1, by omega⟩ ≤ schubertKernelSubspace A b hℓ f := by
        have hlem := flagSubspaceOrBot_le_schubertKernelSubspace A b hℓ f
          (le_of_eq ht_eq1.symm : schubertCodimE A b hℓ f ≤ 1)
        rwa [flagSubspaceOrBot_of_mem A (by omega) (by omega)] at hlem
      dsimp [t']; rw [schubertCodimETrunc_def, inf_of_le_right hA_sub_E, Nat.sub_self]
    · right
      have hzero_mul : ((q : ℤ) ^ (t - 1) - 1) *
          (((q : ℤ) ^ t - 1) * (q : ℤ) ^ (α (Fin.last ℓ) - t) -
            (q : ℤ) ^ (α ⟨ℓ - 1, by omega⟩ + 1 - t') * ((q : ℤ) ^ t' - 1)) = 0 := by
        have hz : ((q ^ t - 1 : ℕ) : ℤ) * (F₁.card : ℤ) + ((q - 1 : ℕ) : ℤ) * (F₂.card : ℤ) =
            ((q - 1 : ℕ) : ℤ) * ((q ^ t - 1 : ℕ) : ℤ) *
              ((q ^ (α (Fin.last ℓ) - 1) : ℕ) : ℤ) := by
          exact_mod_cast hlow_eq
        rw [hF₁_card, hF_card, hF₂_card] at hz
        push_cast [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (Nat.one_le_pow t q (by omega)),
          Nat.cast_sub (Nat.one_le_pow t' q (by omega)), Nat.cast_sub hle_sub] at hz
        linarith [hid]
      have hqtm1_z : (q : ℤ) ^ (t - 1) - 1 ≠ 0 := by
        have h1 : 1 < q ^ (t - 1) :=
          lt_of_lt_of_le (by omega : 1 < q) (Nat.le_self_pow (by omega) q)
        have : (1 : ℤ) < (q : ℤ) ^ (t - 1) := by exact_mod_cast h1
        omega
      have hdiff0 := (mul_eq_zero.mp hzero_mul).resolve_left hqtm1_z
      obtain ⟨htt', ha_eq⟩ := (weight_rhs_diff_eq_zero_iff q t t' (α ⟨ℓ - 1, by omega⟩)
        (α (Fin.last ℓ)) hq ht_ge2 htt' ht_le ht'_le ha).mp hdiff0
      exact ⟨htt', ht_ge2, ha_eq⟩
  let _ : Fintype (schubertSupport A b α.le_of_dimensionSeq f) := Fintype.ofFinite _
  refine ⟨hall_min, hcases, ?_⟩
  rcases hcases with ⟨ht_eq1, ht'_eq0⟩ | ⟨htt'_eq, ht_ge2, _⟩
  · have hF₂_zero : F₂.card = 0 := by rw [hF₂_card, ht'_eq0]; simp
    have hθ₂_zero :
        (Finset.univ.filter (fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
          L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)).card = 0 := by
      by_contra hne
      have hpos : 0 < (Finset.univ.filter (fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
          L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)).card := Nat.pos_of_ne_zero hne
      obtain ⟨L, hL⟩ := Finset.card_pos.mp hpos
      have hA_sub_E : A.subspace ⟨ℓ - 1, by omega⟩ ≤ schubertKernelSubspace A b hℓ f := by
        have hlem := flagSubspaceOrBot_le_schubertKernelSubspace A b hℓ f
          (le_of_eq ht_eq1 : schubertCodimE A b hℓ f ≤ 1)
        rwa [flagSubspaceOrBot_of_mem A (by omega) (by omega)] at hlem
      have hL_le : L.1.submodule ≤ schubertKernelSubspace A b hℓ f :=
        ((Finset.mem_filter.mp hL).2).trans hA_sub_E
      have hproj_surj := schubertIncidenceProj_surjective A b hℓ f
      obtain ⟨p, hp⟩ := hproj_surj L
      have hx_mem : (p.1.2 : V) ∈ L.1.submodule := by
        have hsup := congrArg (fun z : schubertSupport A b α.le_of_dimensionSeq f ↦
          z.1.submodule) hp
        rw [submodule_schubertIncidenceProj] at hsup
        rw [← hsup]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      have hxE : (p.1.2 : V) ∈ schubertKernelSubspace A b hℓ f := hL_le hx_mem
      have h0 := ((mem_schubertKernelSubspace_iff A b hℓ f p.1.2).mp hxE).2
      have h0' := congr_fun h0 p.1.1
      rw [schubertEval_apply, Pi.zero_apply] at h0'
      exact p.2 (by simpa [wedgeTruncate_def] using h0')
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hF₂_zero]
    convert (by rw [hθ₂_zero]; simp :
      (Finset.univ.filter (fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
        L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)).card *
          (q ^ ℓ * (q ^ t - 1)) = 0 * q ^ α.truncate.delta)
  · have hsum₂_eq :
        (∑ x ∈ F₂, hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) =
          F₂.card * q ^ α.truncate.delta := by
      calc (∑ x ∈ F₂, hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x)))
          = ∑ _ ∈ F₂, q ^ α.truncate.delta :=
            Finset.sum_congr rfl fun x hx ↦
              hall_min x ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).1
        _ = F₂.card * q ^ α.truncate.delta := by rw [Finset.sum_const, smul_eq_mul]
    have hsum₁_eq :
        (∑ x ∈ F₁, hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) =
          F₁.card * q ^ α.truncate.delta := by
      calc (∑ x ∈ F₁, hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x)))
          = ∑ _ ∈ F₁, q ^ α.truncate.delta :=
            Finset.sum_congr rfl fun x hx ↦
              hall_min x ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).1
        _ = F₁.card * q ^ α.truncate.delta := by rw [Finset.sum_const, smul_eq_mul]
    rw [hsum₁_eq, hsum₂_eq] at hineq
    have h1 : (q - 1) * (q ^ t - 1) * q ^ ℓ * q ^ α.delta =
        (q ^ t - 1) * (F₁.card * q ^ α.truncate.delta) +
          (q - 1) * (F₂.card * q ^ α.truncate.delta) := by
      have : (q - 1) * (q ^ t - 1) * q ^ ℓ * q ^ α.delta =
          (q - 1) * (q ^ t - 1) * q ^ (ℓ + α.delta) := by rw [pow_add]; ring
      rw [this, ← heq_chain]; ring
    set θ₂ := (Finset.univ.filter (fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
      L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)).card
    set θ₁ := (Finset.univ.filter (fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
      ¬ (L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩))).card
    set S₂ := ∑ L ∈ Finset.univ.filter (fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
      L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩),
      (Finset.univ.filter (fun p : SchubertIncidence A b hℓ f ↦
        schubertIncidenceProj A b hℓ f p = L)).card
    have hcard_supp : hammingNorm (schubertEval A b α.le_of_dimensionSeq f) =
        Fintype.card (schubertSupport A b α.le_of_dimensionSeq f) := by
      rw [hammingNorm, Finset.filter_congr_decidable]
      refine Finset.card_bij'
        (fun L hL ↦ ⟨L.1, (mem_schubertSupport_iff A b _ f L.1).mpr
          ⟨L.2, by have h1' := (Finset.mem_filter.mp hL).2; rwa [schubertEval_apply] at h1'⟩⟩)
        (fun L _ ↦ ⟨L.1, ((mem_schubertSupport_iff A b _ f L.1).mp L.2).1⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun L _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [schubertEval_apply]; exact ((mem_schubertSupport_iff A b _ f L.1).mp L.2).2⟩)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have hsupp_split : Fintype.card (schubertSupport A b α.le_of_dimensionSeq f) = θ₁ + θ₂ :=
      (Finset.card_univ (α := schubertSupport A b α.le_of_dimensionSeq f)).symm.trans
        ((Finset.card_filter_add_card_filter_not
          (fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
            L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)).symm.trans (add_comm _ _))
    have hinc_card :
        Fintype.card (SchubertIncidence A b hℓ f) =
          F₁.card * q ^ α.truncate.delta + F₂.card * q ^ α.truncate.delta := by
      let π₂ : SchubertIncidence A b hℓ f → Fset := fun p ↦
        ⟨p.1.2, (mem_schubertActiveFinset_iff A b hℓ f p.1.2).mpr fun hxE ↦ by
          have h0 := ((mem_schubertKernelSubspace_iff A b hℓ f p.1.2).mp hxE).2
          have h0' := congr_fun h0 p.1.1
          rw [schubertEval_apply, Pi.zero_apply] at h0'
          exact p.2 (by simpa [wedgeTruncate_def] using h0')⟩
      have hF_sum := Finset.card_eq_sum_card_fiberwise
        (f := π₂) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      rw [Finset.card_univ] at hF_sum
      have hfib_x : ∀ x : Fset,
          (Finset.univ.filter (fun p : SchubertIncidence A b hℓ f ↦ π₂ p = x)).card =
            hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x.1)) := by
        intro x
        rw [hammingNorm, Finset.filter_congr_decidable, ← Fintype.card_coe, ← Fintype.card_coe]
        refine Fintype.card_congr
          ⟨fun p ↦ ⟨p.1.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [schubertEval_apply]
            have h := p.1.2
            have hp2 : p.1.1.2 = x.1 :=
              congrArg (fun z : Fset ↦ (z.1 : A.subspace (Fin.last ℓ))) (Finset.mem_filter.mp p.2).2
            rwa [hp2] at h⟩⟩,
           fun L' ↦ ⟨⟨(L'.1, x.1), by
            have h1' := (Finset.mem_filter.mp L'.2).2
            rwa [schubertEval_apply] at h1'⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩,
           fun p ↦ Subtype.ext (Subtype.ext (Prod.ext rfl
            (congrArg (fun z : Fset ↦ (z.1 : A.subspace (Fin.last ℓ)))
              (Finset.mem_filter.mp p.2).2).symm)),
           fun _ ↦ rfl⟩
      rw [hF_sum]; simp_rw [hfib_x]
      have hpartF : (Finset.univ : Finset Fset) =
          @Finset.filter _ (fun x : Fset ↦ (x.1 : V) ∉ A.subspace ⟨ℓ - 1, by omega⟩)
              (Classical.decPred _) Finset.univ ∪
            @Finset.filter _ (fun x : Fset ↦ (x.1 : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩)
              (Classical.decPred _) Finset.univ := by
        ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        exact em' _
      have hdisjF : Disjoint
          (@Finset.filter _ (fun x : Fset ↦ (x.1 : V) ∉ A.subspace ⟨ℓ - 1, by omega⟩)
            (Classical.decPred _) Finset.univ)
          (@Finset.filter _ (fun x : Fset ↦ (x.1 : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩)
            (Classical.decPred _) Finset.univ) := by
        refine Finset.disjoint_left.mpr fun x h1' h2' ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'; exact h1' h2'
      rw [hpartF, Finset.sum_union hdisjF]
      have hb1 :
          (@Finset.filter _ (fun x : Fset ↦ (x.1 : V) ∉ A.subspace ⟨ℓ - 1, by omega⟩)
            (Classical.decPred _) Finset.univ).card = F₁.card := by
        refine Finset.card_bij'
          (fun x _ ↦ x.1)
          (fun x hx ↦ ⟨x, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx |>.1⟩)
          (fun x hx ↦ (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨x.2, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx |>.2⟩)
          (fun x hx ↦ (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨Finset.mem_univ _, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx |>.2⟩)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      have hb2 :
          (@Finset.filter _ (fun x : Fset ↦ (x.1 : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩)
            (Classical.decPred _) Finset.univ).card = F₂.card := by
        refine Finset.card_bij'
          (fun x _ ↦ x.1)
          (fun x hx ↦ ⟨x, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx |>.1⟩)
          (fun x hx ↦ (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨x.2, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx |>.2⟩)
          (fun x hx ↦ (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨Finset.mem_univ _, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx |>.2⟩)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      have hconst1 :
          (∑ x ∈ @Finset.filter _ (fun x : Fset ↦ (x.1 : V) ∉ A.subspace ⟨ℓ - 1, by omega⟩)
              (Classical.decPred _) Finset.univ,
            hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x.1))) =
          (@Finset.filter _ (fun x : Fset ↦ (x.1 : V) ∉ A.subspace ⟨ℓ - 1, by omega⟩)
              (Classical.decPred _) Finset.univ).card *
            q ^ α.truncate.delta := by
        calc (∑ x ∈ @Finset.filter _ (fun x : Fset ↦ (x.1 : V) ∉ A.subspace ⟨ℓ - 1, by omega⟩)
                (Classical.decPred _) Finset.univ,
                hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x.1)))
            = ∑ _ ∈ @Finset.filter _ (fun x : Fset ↦ (x.1 : V) ∉ A.subspace ⟨ℓ - 1, by omega⟩)
                (Classical.decPred _) Finset.univ,
                q ^ α.truncate.delta :=
              Finset.sum_congr rfl fun x _ ↦ hall_min x.1 x.2
          _ = _ := by rw [Finset.sum_const, smul_eq_mul]
      have hconst2 :
          (∑ x ∈ @Finset.filter _ (fun x : Fset ↦ (x.1 : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩)
              (Classical.decPred _) Finset.univ,
            hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x.1))) =
          (@Finset.filter _ (fun x : Fset ↦ (x.1 : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩)
              (Classical.decPred _) Finset.univ).card *
            q ^ α.truncate.delta := by
        calc (∑ x ∈ @Finset.filter _ (fun x : Fset ↦ (x.1 : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩)
                (Classical.decPred _) Finset.univ,
                hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x.1)))
            = ∑ _ ∈ @Finset.filter _ (fun x : Fset ↦ (x.1 : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩)
                (Classical.decPred _) Finset.univ,
                q ^ α.truncate.delta :=
              Finset.sum_congr rfl fun x _ ↦ hall_min x.1 x.2
          _ = _ := by rw [Finset.sum_const, smul_eq_mul]
      rw [hconst1, hconst2, hb1, hb2]
    have hL_sum := Finset.card_eq_sum_card_fiberwise
      (f := schubertIncidenceProj A b hℓ f) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ] at hL_sum
    have hpartL : (Finset.univ : Finset (schubertSupport A b α.le_of_dimensionSeq f)) =
        Finset.univ.filter (fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
          ¬ (L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)) ∪
        Finset.univ.filter (fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
          L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩) := by
      ext L; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact em' _
    have hdisjL : Disjoint
        (Finset.univ.filter (fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
          ¬ (L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)))
        (Finset.univ.filter (fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
          L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)) := by
      refine Finset.disjoint_left.mpr fun L h1' h2' ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'; exact h1' h2'
    rw [hpartL, Finset.sum_union hdisjL] at hL_sum
    have hL1_sum :
        (∑ L ∈ Finset.univ.filter (fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
          ¬ (L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)),
          (Finset.univ.filter (fun p : SchubertIncidence A b hℓ f ↦
            schubertIncidenceProj A b hℓ f p = L)).card) = θ₁ * (q ^ ℓ * (q - 1)) := by
      have hterm : ∀ L ∈ Finset.univ.filter (fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
          ¬ (L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)),
          (Finset.univ.filter (fun p : SchubertIncidence A b hℓ f ↦
            schubertIncidenceProj A b hℓ f p = L)).card = q ^ ℓ * (q - 1) := fun L hL ↦ by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact card_fiber_schubertIncidenceProj_of_not_le hℓ_pos A b hℓ f L
          (Finset.mem_filter.mp hL).2
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hS₂_le : S₂ ≤ θ₂ * (q ^ ℓ * (q ^ t - 1)) := by
      calc S₂
          ≤ ∑ _ ∈ Finset.univ.filter (fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
            L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩), (q ^ ℓ * (q ^ t - 1)) := by
            refine Finset.sum_le_sum fun L hL ↦ ?_
            rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
            exact card_fiber_schubertIncidenceProj_le_of_le hℓ_pos A b hℓ f L
              (Finset.mem_filter.mp hL).2
        _ = θ₂ * (q ^ ℓ * (q ^ t - 1)) := by rw [Finset.sum_const, smul_eq_mul]
    have hwt_eq : θ₁ + θ₂ = q ^ α.delta := by rw [← hsupp_split, ← hcard_supp, hmin]
    have h_eq1 : (q - 1) * (q ^ t - 1) * q ^ ℓ * (θ₁ + θ₂) =
        (q ^ t - 1) * (F₁.card * q ^ α.truncate.delta) +
          (q - 1) * (F₂.card * q ^ α.truncate.delta) := by rw [hwt_eq]; exact h1
    set A₁ := F₁.card * q ^ α.truncate.delta
    set A₂ := F₂.card * q ^ α.truncate.delta
    have hA₁_eq : A₁ = θ₁ * (q ^ ℓ * (q - 1)) := by
      let P1 := @Finset.filter _ (fun p : SchubertIncidence A b hℓ f ↦
        (p.1.2 : V) ∉ A.subspace ⟨ℓ - 1, by omega⟩) (Classical.decPred _) Finset.univ
      have hproj_le : ∀ p : SchubertIncidence A b hℓ f,
          (schubertIncidenceProj A b hℓ f p).1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩ ↔
            (p.1.2 : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩ := fun p ↦ by
        have hL'_le : p.1.1.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩ := by
          have h := le_last_of_mem_schubertVariety p.1.1.2 hℓ_pos
          rwa [partialFlagTruncate_subspace] at h
        rw [submodule_schubertIncidenceProj, sup_le_iff, Submodule.span_le,
          Set.singleton_subset_iff]
        exact and_iff_right hL'_le
      let π₂ : SchubertIncidence A b hℓ f → Fset := fun p ↦
        ⟨p.1.2, (mem_schubertActiveFinset_iff A b hℓ f p.1.2).mpr fun hxE ↦ by
          have h0 := ((mem_schubertKernelSubspace_iff A b hℓ f p.1.2).mp hxE).2
          have h0' := congr_fun h0 p.1.1
          rw [schubertEval_apply, Pi.zero_apply] at h0'
          exact p.2 (by simpa [wedgeTruncate_def] using h0')⟩
      have hfib_x : ∀ x : Fset,
          (Finset.univ.filter (fun p : SchubertIncidence A b hℓ f ↦ π₂ p = x)).card =
            hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x.1)) := by
        intro x
        rw [hammingNorm, Finset.filter_congr_decidable, ← Fintype.card_coe, ← Fintype.card_coe]
        refine Fintype.card_congr
          ⟨fun p ↦ ⟨p.1.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [schubertEval_apply]
            have h := p.1.2
            have hp2 : p.1.1.2 = x.1 :=
              congrArg (fun z : Fset ↦ (z.1 : A.subspace (Fin.last ℓ))) (Finset.mem_filter.mp p.2).2
            rwa [hp2] at h⟩⟩,
           fun L' ↦ ⟨⟨(L'.1, x.1), by
            have h1' := (Finset.mem_filter.mp L'.2).2
            rwa [schubertEval_apply] at h1'⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩,
           fun p ↦ Subtype.ext (Subtype.ext (Prod.ext rfl
            (congrArg (fun z : Fset ↦ (z.1 : A.subspace (Fin.last ℓ)))
              (Finset.mem_filter.mp p.2).2).symm)),
           fun _ ↦ rfl⟩
      have hP1_F : P1.card = ∑ x ∈ F₁,
          hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x)) := by
        have hmap : P1.card = ∑ x ∈ F₁, (P1.filter (fun p ↦ (π₂ p).1 = x)).card :=
          Finset.card_eq_sum_card_fiberwise fun p hp ↦
            (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
              ⟨(π₂ p).2, ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp).2⟩
        rw [hmap]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx' : x ∈ Fset := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).1
        have hxA : (x : V) ∉ A.subspace ⟨ℓ - 1, by omega⟩ :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).2
        rw [← hfib_x ⟨x, hx'⟩]
        refine Finset.card_bij'
          (fun p _ ↦ p)
          (fun p _ ↦ p)
          (fun p hp ↦ by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ?_⟩
            exact (Finset.mem_filter.mp hp).2)
          (fun p hp ↦ by
            have hpx : (π₂ p).1 = x := congrArg Subtype.val (Finset.mem_filter.mp hp).2
            refine Finset.mem_filter.mpr ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
              ⟨Finset.mem_univ _, ?_⟩, hpx⟩
            change (p.1.2 : V) ∉ A.subspace ⟨ℓ - 1, by omega⟩
            have hpx2 : p.1.2 = x := hpx
            rwa [hpx2])
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      have hP1_W : P1.card = θ₁ * (q ^ ℓ * (q - 1)) := by
        have hmap : P1.card = ∑ L ∈ Finset.univ.filter (fun L :
            schubertSupport A b α.le_of_dimensionSeq f ↦
              ¬ (L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)),
            (P1.filter (fun p ↦ schubertIncidenceProj A b hℓ f p = L)).card :=
          Finset.card_eq_sum_card_fiberwise fun p hp ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              mt (hproj_le p).mp ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp).2⟩
        rw [hmap]
        have hterm : ∀ L ∈ Finset.univ.filter (fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
            ¬ (L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)),
            (P1.filter (fun p ↦ schubertIncidenceProj A b hℓ f p = L)).card = q ^ ℓ * (q - 1) := by
          intro L hL
          have heq : (P1.filter (fun p ↦ schubertIncidenceProj A b hℓ f p = L)).card =
              (Finset.univ.filter (fun p : SchubertIncidence A b hℓ f ↦
                schubertIncidenceProj A b hℓ f p = L)).card := by
            refine Finset.card_bij' (fun p _ ↦ p) (fun p _ ↦ p)
              (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
              (fun p hp ↦ Finset.mem_filter.mpr
                ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _,
                  mt (hproj_le p).mpr (by
                    rw [(Finset.mem_filter.mp hp).2]; exact (Finset.mem_filter.mp hL).2)⟩,
                  (Finset.mem_filter.mp hp).2⟩)
              (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
          rw [heq, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
          exact card_fiber_schubertIncidenceProj_of_not_le hℓ_pos A b hℓ f L
            (Finset.mem_filter.mp hL).2
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
      rw [← hsum₁_eq, ← hP1_F, hP1_W]
    have hmul1 : (q ^ t - 1) * A₁ = (q - 1) * (q ^ t - 1) * q ^ ℓ * θ₁ := by
      rw [hA₁_eq]; ring
    have hmul2 : (q - 1) * (q ^ t - 1) * q ^ ℓ * θ₂ =
        (q - 1) * (θ₂ * (q ^ ℓ * (q ^ t - 1))) := by ring
    have h_diff : (q - 1) * (θ₂ * (q ^ ℓ * (q ^ t - 1))) = (q - 1) * A₂ := by
      rw [← hmul2]
      have h_sum_eq :
          (q - 1) * (q ^ t - 1) * q ^ ℓ * θ₁ + (q - 1) * (q ^ t - 1) * q ^ ℓ * θ₂ =
            (q ^ t - 1) * A₁ + (q - 1) * A₂ := by
        rw [← mul_add]; exact h_eq1
      omega
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) h_diff

/-- **Theorem 2.5 (equality in the weight inequality (5))** (`minimum_weight_codewords`):
if $\ell + 1 \ge 2$ and $c_f \in C_\alpha(\ell + 1, m)$ has minimum weight $q^{\delta(\alpha)}$,
then equality holds in Lemma 2.4 (`hammingNorm_schubertEval_ineq`). -/
theorem hammingNorm_schubertEval_ineq_eq_of_minimum_weight [Fintype F] [DecidableEq F]
    [FiniteDimensional F V] {ℓ m : ℕ} (hℓ_pos : 1 ≤ ℓ) {α : DimensionSeq (ℓ + 1) m}
    (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m)
    {f : ⋀[F]^(m - (ℓ + 1)) V}
    (hmin : hammingNorm (schubertEval A b α.le_of_dimensionSeq f) = Fintype.card F ^ α.delta) :
    let q := Fintype.card F
    let t := schubertCodimE A b hℓ f
    let Fset := schubertActiveFinset A b hℓ f
    (q - 1) * (q ^ t - 1) * q ^ ℓ * hammingNorm (schubertEval A b α.le_of_dimensionSeq f) =
      (q ^ t - 1) *
        (∑ x ∈ @Finset.filter _
            (fun x : A.subspace (Fin.last ℓ) ↦ (x : V) ∉ A.subspace ⟨ℓ - 1, by omega⟩)
            (Classical.decPred _) Fset,
          hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) +
      (q - 1) *
        (∑ x ∈ @Finset.filter _
            (fun x : A.subspace (Fin.last ℓ) ↦ (x : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩)
            (Classical.decPred _) Fset,
          hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) := by
  classical
  dsimp only
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set t := schubertCodimE A b hℓ f
  set t' := schubertCodimETrunc hℓ_pos A b hℓ f
  set Fset := schubertActiveFinset A b hℓ f
  let F₁ := @Finset.filter _
    (fun x : A.subspace (Fin.last ℓ) ↦ (x : V) ∉ A.subspace ⟨ℓ - 1, by omega⟩)
    (Classical.decPred _) Fset
  let F₂ := @Finset.filter _
    (fun x : A.subspace (Fin.last ℓ) ↦ (x : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩)
    (Classical.decPred _) Fset
  obtain ⟨hall_min, hcases, _⟩ := minimum_weight_schubertEval_properties hℓ_pos A b hℓ hmin
  have hsum₁ : (∑ x ∈ F₁,
      hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) =
      F₁.card * q ^ α.truncate.delta := by
    calc _ = ∑ _ ∈ F₁, q ^ α.truncate.delta := Finset.sum_congr rfl fun x hx ↦
          hall_min x ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).1
      _ = F₁.card * q ^ α.truncate.delta := by rw [Finset.sum_const, smul_eq_mul]
  have hsum₂ : (∑ x ∈ F₂,
      hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) =
      F₂.card * q ^ α.truncate.delta := by
    calc _ = ∑ _ ∈ F₂, q ^ α.truncate.delta := Finset.sum_congr rfl fun x hx ↦
          hall_min x ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).1
      _ = F₂.card * q ^ α.truncate.delta := by rw [Finset.sum_const, smul_eq_mul]
  change _ = (q ^ t - 1) * (∑ x ∈ F₁, _) + (q - 1) * (∑ x ∈ F₂, _)
  rw [hmin, hsum₁, hsum₂]
  have hF_split : F₁.card + F₂.card = Fset.card := by
    have h1 := @Finset.card_filter_add_card_filter_not _ Fset
      (fun x : A.subspace (Fin.last ℓ) ↦ (x : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩)
      (Classical.decPred _) (Classical.decPred _)
    have hF₁_eq : F₁.card = (@Finset.filter _ (fun x : A.subspace (Fin.last ℓ) ↦
        ¬ ((x : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩)) (Classical.decPred _) Fset).card := by
      congr 2
    rw [hF₁_eq, add_comm]; simpa [F₂] using h1
  have hF_card : Fset.card = q ^ (α (Fin.last ℓ) - t) * (q ^ t - 1) :=
    card_schubertActiveFinset A b hℓ f
  have hF₂_card : F₂.card = q ^ (α ⟨ℓ - 1, by omega⟩ - t') * (q ^ t' - 1) := by
    simpa [F₂, Fset, q, t'] using card_schubertActiveFinset_inter_penultimate hℓ_pos A b hℓ f
  have hF₁_card : F₁.card = Fset.card - F₂.card := by omega
  have hpow_eq : ℓ + α.delta = (α (Fin.last ℓ) - 1) + α.truncate.delta := by
    have hdel := α.delta_eq_delta_truncate_add
    have hidx := α.index_add_one_le (Fin.last ℓ)
    dsimp at hidx; omega
  have hlow_eq : (q ^ t - 1) * F₁.card + (q - 1) * F₂.card =
      (q - 1) * (q ^ t - 1) * q ^ (α (Fin.last ℓ) - 1) := by
    rcases hcases with ⟨ht_eq1, ht'_eq0⟩ | ⟨htt', ht_ge2, ha_eq⟩
    · change t = 1 at ht_eq1; change t' = 0 at ht'_eq0
      have hF₂_0 : F₂.card = 0 := by rw [hF₂_card, ht'_eq0]; simp
      rw [hF₂_0, mul_zero, add_zero, hF₁_card, hF₂_0, Nat.sub_zero, hF_card, ht_eq1, pow_one]
      ring
    · have ht_le : t ≤ α (Fin.last ℓ) := by
        change schubertCodimE A b hℓ f ≤ α (Fin.last ℓ)
        rw [schubertCodimE_def, A.finrank_subspace]; exact Nat.sub_le _ _
      have ht'_le : t' ≤ α ⟨ℓ - 1, by omega⟩ := by
        change schubertCodimETrunc hℓ_pos A b hℓ f ≤ α ⟨ℓ - 1, by omega⟩
        rw [schubertCodimETrunc_def, A.finrank_subspace]; exact Nat.sub_le _ _
      have ha : α ⟨ℓ - 1, by omega⟩ + 1 ≤ α (Fin.last ℓ) :=
        α.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hid := weight_rhs_identity q t t' (α ⟨ℓ - 1, by omega⟩) (α (Fin.last ℓ))
        (by omega) ht_le ht'_le
      have hdiff0 := (weight_rhs_diff_eq_zero_iff q t t' (α ⟨ℓ - 1, by omega⟩)
        (α (Fin.last ℓ)) hq ht_ge2 (by omega) ht_le ht'_le ha).mpr ⟨htt', ha_eq⟩
      have hle_sub := le_sub_mul_pow_sub_one q t t' (α ⟨ℓ - 1, by omega⟩) (α (Fin.last ℓ))
        hq (by omega) ht_le ht'_le ha
      have hz : ((q ^ t - 1 : ℕ) : ℤ) * (F₁.card : ℤ) + ((q - 1 : ℕ) : ℤ) * (F₂.card : ℤ) =
          ((q - 1 : ℕ) : ℤ) * ((q ^ t - 1 : ℕ) : ℤ) *
            ((q ^ (α (Fin.last ℓ) - 1) : ℕ) : ℤ) := by
        rw [hF₁_card, hF_card, hF₂_card]
        push_cast [Nat.cast_sub (by omega : 1 ≤ q),
          Nat.cast_sub (Nat.one_le_pow t q (by omega)),
          Nat.cast_sub (Nat.one_le_pow t' q (by omega)), Nat.cast_sub hle_sub]
        rw [hdiff0, mul_zero, add_zero] at hid
        exact hid
      exact_mod_cast hz
  calc (q - 1) * (q ^ t - 1) * q ^ ℓ * q ^ α.delta
      = (q - 1) * (q ^ t - 1) * q ^ (ℓ + α.delta) := by rw [pow_add]; ring
    _ = ((q - 1) * (q ^ t - 1) * q ^ (α (Fin.last ℓ) - 1)) * q ^ α.truncate.delta := by
        rw [hpow_eq, pow_add]; ring
    _ = ((q ^ t - 1) * F₁.card + (q - 1) * F₂.card) * q ^ α.truncate.delta := by
        rw [hlow_eq]
    _ = (q ^ t - 1) * (F₁.card * q ^ α.truncate.delta) +
          (q - 1) * (F₂.card * q ^ α.truncate.delta) := by ring

/-- **Remark 2.6** (`theta_2`): when $c_f \in C_\alpha(\ell + 1, m)$ ($\ell \ge 1$) has minimum
weight $q^{\delta(\alpha)}$ and $t := \codim_{A_{\ell+1}} E \ge 2$, the number $\theta_2$ of
subspaces $L \in W_\alpha(f)$ contained in $A_\ell$ equals $q^{\delta(\alpha) - t}$. -/
theorem card_schubertSupport_le_penultimate_of_minimum_weight [Fintype F] [DecidableEq F]
    [FiniteDimensional F V] {ℓ m : ℕ} (hℓ_pos : 1 ≤ ℓ) {α : DimensionSeq (ℓ + 1) m}
    (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m)
    {f : ⋀[F]^(m - (ℓ + 1)) V}
    (hmin : hammingNorm (schubertEval A b α.le_of_dimensionSeq f) = Fintype.card F ^ α.delta)
    (ht2 : 2 ≤ schubertCodimE A b hℓ f) :
    Nat.card {L : schubertSupport A b α.le_of_dimensionSeq f //
      L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩} =
      Fintype.card F ^ (α.delta - schubertCodimE A b hℓ f) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set t := schubertCodimE A b hℓ f
  obtain ⟨_, hcases, hrem⟩ := minimum_weight_schubertEval_properties hℓ_pos A b hℓ hmin
  obtain ⟨htt', _, ha_eq⟩ := hcases.resolve_left (fun h ↦ by omega)
  have hF₂ := card_schubertActiveFinset_inter_penultimate hℓ_pos A b hℓ f
  rw [htt'] at hF₂
  rw [hF₂] at hrem
  have ht_le : t ≤ α ⟨ℓ - 1, by omega⟩ := by
    have h1 : schubertCodimETrunc hℓ_pos A b hℓ f ≤ α ⟨ℓ - 1, by omega⟩ := by
      rw [schubertCodimETrunc_def, A.finrank_subspace]; exact Nat.sub_le _ _
    omega
  have hqt_pos : 0 < q ^ t - 1 := by
    have : 2 ≤ q ^ t := le_trans hq (Nat.le_self_pow (by omega) q)
    omega
  have hden_pos : 0 < q ^ ℓ * (q ^ t - 1) := Nat.mul_pos (pow_pos (by omega) _) hqt_pos
  have hθ₂_eq :
      Nat.card {L : schubertSupport A b α.le_of_dimensionSeq f //
          L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩} * q ^ ℓ =
        q ^ ((α ⟨ℓ - 1, by omega⟩ - t) + α.truncate.delta) := by
    have hmul' :
        (Nat.card {L : schubertSupport A b α.le_of_dimensionSeq f //
            L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩} * q ^ ℓ) * (q ^ t - 1) =
          q ^ ((α ⟨ℓ - 1, by omega⟩ - t) + α.truncate.delta) * (q ^ t - 1) := by
      calc (Nat.card {L : schubertSupport A b α.le_of_dimensionSeq f //
              L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩} * q ^ ℓ) * (q ^ t - 1)
          = Nat.card {L : schubertSupport A b α.le_of_dimensionSeq f //
              L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩} * (q ^ ℓ * (q ^ t - 1)) := by ring
        _ = (q ^ (α ⟨ℓ - 1, by omega⟩ - t) * (q ^ t - 1)) * q ^ α.truncate.delta := hrem
        _ = (q ^ (α ⟨ℓ - 1, by omega⟩ - t) * q ^ α.truncate.delta) * (q ^ t - 1) := by ring
        _ = q ^ ((α ⟨ℓ - 1, by omega⟩ - t) + α.truncate.delta) * (q ^ t - 1) := by
            rw [← pow_add]
    exact Nat.eq_of_mul_eq_mul_right hqt_pos hmul'
  have hθ₂_pos :
      1 ≤ Nat.card {L : schubertSupport A b α.le_of_dimensionSeq f //
        L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩} := by
    by_contra h0
    have hzero :
        Nat.card {L : schubertSupport A b α.le_of_dimensionSeq f //
          L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩} = 0 := by omega
    rw [hzero, zero_mul] at hθ₂_eq
    have hpow_pos : 0 < q ^ ((α ⟨ℓ - 1, by omega⟩ - t) + α.truncate.delta) :=
      pow_pos (by omega) _
    omega
  have hexp_ge : ℓ ≤ (α ⟨ℓ - 1, by omega⟩ - t) + α.truncate.delta := by
    refine (Nat.pow_le_pow_iff_right hq).mp ?_
    rw [← hθ₂_eq]
    exact Nat.le_mul_of_pos_left _ hθ₂_pos
  have hexp : (α ⟨ℓ - 1, by omega⟩ - t) + α.truncate.delta = ℓ + (α.delta - t) := by
    have hidx := α.index_add_one_le ⟨ℓ - 1, by omega⟩
    have hdel := α.delta_eq_delta_truncate_add
    dsimp at hidx
    rw [ha_eq] at hdel
    omega
  have hmul :
      Nat.card {L : schubertSupport A b α.le_of_dimensionSeq f //
        L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩} * (q ^ ℓ * (q ^ t - 1)) =
      q ^ (α.delta - t) * (q ^ ℓ * (q ^ t - 1)) := by
    calc Nat.card {L : schubertSupport A b α.le_of_dimensionSeq f //
            L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩} * (q ^ ℓ * (q ^ t - 1))
        = (q ^ (α ⟨ℓ - 1, by omega⟩ - t) * (q ^ t - 1)) * q ^ α.truncate.delta := hrem
      _ = q ^ ((α ⟨ℓ - 1, by omega⟩ - t) + α.truncate.delta) * (q ^ t - 1) := by
          rw [pow_add]; ring
      _ = q ^ (ℓ + (α.delta - t)) * (q ^ t - 1) := by rw [hexp]
      _ = q ^ (α.delta - t) * (q ^ ℓ * (q ^ t - 1)) := by rw [pow_add]; ring
  exact Nat.eq_of_mul_eq_mul_right hden_pos hmul

end MinimumDistance

end Papers.arxiv_2609_04916
