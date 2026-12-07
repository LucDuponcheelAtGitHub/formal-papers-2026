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

public import Papers.arxiv_2609_04916.EvaluationCodes

/-!
# Hamming Weight of Schubert Decomposable Codewords

This module proves that every Schubert decomposable element $f \in \bigwedge^{m-\ell} V$ with
respect to a partial flag $A$ adapted to $\alpha \in I(\ell, m)$ yields a Schubert codeword
`schubertEval A b hℓ f` of Hamming weight $q^{\delta(\alpha)}$, as cited in Section 2 of Muskan
Khaneja and Prasant Singh, *Minimum Schubert Codewords and Second-Minimum Grassmann Codewords*
(`arXiv:2609.04916v2`).

## Main declarations

- `Papers.arxiv_2609_04916.hammingNorm_schubertEval_of_isSchubertDecomposable`:
  if `IsSchubertDecomposable A f`, then
  `hammingNorm (schubertEval A b hℓ f) = Fintype.card F ^ α.delta`.
- `Papers.arxiv_2609_04916.counterexample_def21_omits_last_zero_codeword`:
  counterexample showing that omitting the terminal endpoint $p_{u+1} = \ell$ in Definition 2.1
  (`main.tex:178`) admits a zero codeword of weight $0 \ne q^{\delta(\alpha)}$.

## Source correspondence

- Section 2 (`main.tex`, lines 175–185): Definition 2.1 and the
  weight $q^{\delta(\alpha)}$ of Schubert decomposable codewords.

## Formalization Notes

- Section 2 (`main.tex`, line 178): Definition 2.1 writes $i = 1, \dots, u$, omitting the terminal
  endpoint $p_{u+1} = \ell$ defined at line 164; `counterexample_def21_omits_last_zero_codeword`
  shows that without $p_{u+1} = \ell$ the weight formula $q^{\delta(\alpha)}$ fails even for
  non-consecutive $\alpha = (1, 3) \in I(2, 4)$.
-/

public section

namespace Papers.arxiv_2609_04916

open scoped BigOperators
open scoped Papers.arxiv_2609_04916

section SchubertDecomposableWeight

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private def mkGrassmannian [FiniteDimensional F V] {ℓ : ℕ} (U : Submodule F V)
    (h : Module.finrank F U = ℓ) : Grassmannian F ℓ V :=
  ⟨U, inferInstance, h⟩

@[simp]
private lemma submodule_mkGrassmannian [FiniteDimensional F V] {ℓ : ℕ} (U : Submodule F V)
    (h : Module.finrank F U = ℓ) : (mkGrassmannian U h).submodule = U := rfl

private lemma card_filter_le_fin {ℓ : ℕ} (p : Fin ℓ) :
    (Finset.univ.filter (· ≤ p)).card = p.1 + 1 := by
  have hmap : Finset.univ.filter (· ≤ p) =
      Finset.univ.map (Fin.castLEEmb (Nat.succ_le_of_lt p.2)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply, Fin.le_def]
    exact ⟨fun h ↦ ⟨⟨k.1, Nat.lt_succ_of_le h⟩, rfl⟩,
      fun ⟨r, hr⟩ ↦ hr ▸ Nat.le_of_lt_succ r.2⟩
  rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_le_and_finrank_eq_add_and_inf_eq [Fintype F] [Fintype V]
    (P a w : Submodule F V) (hwa : w ≤ a) (haP : a ≤ P) (d : ℕ)
    [DecidablePred fun U : Submodule F V ↦
      U ≤ P ∧ Module.finrank F U = Module.finrank F w + d ∧ U ⊓ a = w] :
    (Finset.univ.filter
      (fun U : Submodule F V ↦
        U ≤ P ∧ Module.finrank F U = Module.finrank F w + d ∧ U ⊓ a = w)).card =
      qBinom (Fintype.card F) (Module.finrank F P - Module.finrank F a) d *
        Fintype.card F ^ ((Module.finrank F a - Module.finrank F w) * d) := by
  classical
  have hdim_a := (Submodule.comapSubtypeEquivOfLe haP).finrank_eq
  have hdim_w := (Submodule.comapSubtypeEquivOfLe (hwa.trans haP)).finrank_eq
  have hcard := Submodule.card_finrank_eq_add_and_inf_eq
    (a.comap P.subtype) (w.comap P.subtype) (Submodule.comap_mono hwa) d
  rw [hdim_a, hdim_w] at hcard; rw [← hcard]
  refine Finset.card_bij' (fun U _ ↦ U.comap P.subtype) (fun u _ ↦ u.map P.subtype) ?_ ?_ ?_
    (fun u _ ↦ Submodule.comap_map_eq_of_injective P.injective_subtype u)
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
    exact ⟨(Submodule.comapSubtypeEquivOfLe hU.1).finrank_eq.trans hU.2.1,
      by rw [← Submodule.comap_inf, hU.2.2]⟩
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    refine ⟨Submodule.map_subtype_le P u,
      (Submodule.equivMapOfInjective P.subtype P.injective_subtype u).symm.finrank_eq.trans hu.1,
      ?_⟩
    have h1 := congr_arg (Submodule.map P.subtype) hu.2
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr (hwa.trans haP)] at h1
    refine le_antisymm ?_ (le_inf (h1 ▸ Submodule.map_mono inf_le_left) hwa)
    rw [← h1]; rintro x ⟨⟨y, hyu, rfl⟩, hxa⟩; exact ⟨y, ⟨hyu, hxa⟩, rfl⟩
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hU.1]

private def IsValidPrefix {ℓ m : ℕ} {α : DimensionSeq ℓ m} (A : PartialFlag F V α)
    (f : ⋀[F]^(m - ℓ) V) (p : Fin ℓ) (U : Submodule F V) : Prop :=
  U ≤ A.subspace p ∧ U ⊓ annihilatorSubspace f = ⊥ ∧
    ∀ q : Fin ℓ, q ≤ p → α.IsBlockEndpoint q → q.1 + 1 ≤ Module.finrank F ↥(U ⊓ A.subspace q)

private lemma isValidPrefix_inf_of_le {ℓ m : ℕ} {α : DimensionSeq ℓ m} {A : PartialFlag F V α}
    {f : ⋀[F]^(m - ℓ) V} {p q : Fin ℓ} (hqp : q ≤ p) {U : Submodule F V}
    (hU : IsValidPrefix A f p U) : IsValidPrefix A f q (U ⊓ A.subspace q) := by
  refine ⟨inf_le_right, ?_, fun r hrq hr ↦ ?_⟩
  · rw [← le_bot_iff, ← hU.2.1]; exact inf_le_inf_right _ inf_le_left
  · have heq : U ⊓ A.subspace q ⊓ A.subspace r = U ⊓ A.subspace r := by
      rw [inf_assoc, inf_of_le_right (A.mono hrq)]
    rw [heq]; exact hU.2.2 r (hrq.trans hqp) hr

private lemma isValidPrefix_finrank_and_sup_eq [FiniteDimensional F V] {ℓ m : ℕ}
    {α : DimensionSeq ℓ m} {A : PartialFlag F V α} {f : ⋀[F]^(m - ℓ) V}
    (hf : IsSchubertDecomposable A f) {p : Fin ℓ} (hp : α.IsBlockEndpoint p)
    {U : Submodule F V} (hU : IsValidPrefix A f p U) :
    Module.finrank F U = p.1 + 1 ∧ U ⊔ (annihilatorSubspace f ⊓ A.subspace p) = A.subspace p := by
  have hp_le : p.1 + 1 ≤ Module.finrank F U := by
    have h1 := hU.2.2 p le_rfl hp; rwa [inf_of_le_left hU.1] at h1
  set W := annihilatorSubspace f ⊓ A.subspace p
  have hW_dim : Module.finrank F W = α p - (p.1 + 1) :=
    ((isSchubertDecomposable_iff A f).mp hf).2 p hp
  have hUW_bot : U ⊓ W = ⊥ := by
    rw [← le_bot_iff, ← hU.2.1]; exact inf_le_inf_left U inf_le_left
  have hsup_le : U ⊔ W ≤ A.subspace p := sup_le hU.1 inf_le_right
  have hsup_dim : Module.finrank F ↥(U ⊔ W) ≤ α p := by
    rw [← A.finrank_subspace p]; exact Submodule.finrank_mono hsup_le
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [hUW_bot, finrank_bot, add_zero, hW_dim] at hmod
  have := α.index_add_one_le p
  exact ⟨by omega, Submodule.eq_of_le_of_finrank_eq hsup_le
    (by rw [A.finrank_subspace p]; omega)⟩

private lemma card_isValidPrefix [Fintype F] [FiniteDimensional F V] [Fintype V]
    {ℓ m : ℕ} {α : DimensionSeq ℓ m} (A : PartialFlag F V α) {f : ⋀[F]^(m - ℓ) V}
    (hf : IsSchubertDecomposable A f) :
    ∀ (n : ℕ) (p : Fin ℓ), p.1 = n → α.IsBlockEndpoint p →
      ∀ [DecidablePred (IsValidPrefix A f p)],
        (Finset.univ.filter (IsValidPrefix A f p)).card =
          Fintype.card F ^ (∑ i ∈ Finset.univ.filter (· ≤ p), (α i - (i.1 + 1))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hpn hp _; classical
    rw [Finset.filter_congr_decidable]
    let S : Finset (Fin ℓ) := Finset.univ.filter (fun q : Fin ℓ ↦ q < p ∧ α.IsBlockEndpoint q)
    by_cases hS : S.Nonempty
    · let p₁ : Fin ℓ := S.max' hS
      have hp₁_lt : p₁ < p := (Finset.mem_filter.mp (S.max'_mem hS)).2.1
      have hp₁_bp : α.IsBlockEndpoint p₁ := (Finset.mem_filter.mp (S.max'_mem hS)).2.2
      have hno_between : ∀ k : Fin ℓ, p₁ < k → k < p → ¬ α.IsBlockEndpoint k := fun k h1 h2 h3 ↦
        not_le_of_gt h1 (S.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h2, h3⟩))
      have hbij :
          (Finset.univ.filter (IsValidPrefix A f p)).card =
            ((Finset.univ.filter (IsValidPrefix A f p₁)).sigma
              (fun U₁ ↦ Finset.univ.filter
                (fun U : Submodule F V ↦
                  U ≤ A.subspace p ∧ Module.finrank F U = Module.finrank F U₁ + (p.1 - p₁.1) ∧
                    U ⊓ (U₁ ⊔ (annihilatorSubspace f ⊓ A.subspace p)) = U₁))).card := by
        refine Finset.card_bij' (fun U _ ↦ ⟨U ⊓ A.subspace p₁, U⟩) (fun q _ ↦ q.2) ?_ ?_
          (fun _ _ ↦ rfl) ?_
        · intro U hU
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hU ⊢
          have hU₁ := isValidPrefix_inf_of_le (le_of_lt hp₁_lt) hU
          have hdimU := (isValidPrefix_finrank_and_sup_eq hf hp hU).1
          have hdimU₁ := (isValidPrefix_finrank_and_sup_eq hf hp₁_bp hU₁).1
          have : p₁.1 ≤ p.1 := le_of_lt hp₁_lt
          refine ⟨hU₁, hU.1, by omega, ?_⟩
          rw [inf_comm, sup_inf_assoc_of_le _ (inf_le_left : U ⊓ A.subspace p₁ ≤ U)]
          have hbot : annihilatorSubspace f ⊓ A.subspace p ⊓ U = ⊥ := by
            rw [inf_comm, ← inf_assoc, hU.2.1, bot_inf_eq]
          rw [hbot, sup_bot_eq]
        · rintro ⟨U₁, U⟩ hq
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          obtain ⟨hU₁_dim, hU₁_sup⟩ := isValidPrefix_finrank_and_sup_eq hf hp₁_bp hq.1
          have hAp₁_le : A.subspace p₁ ≤ U₁ ⊔ (annihilatorSubspace f ⊓ A.subspace p) := by
            rw [← hU₁_sup]
            exact sup_le_sup_left (inf_le_inf_left _ (A.mono (le_of_lt hp₁_lt))) U₁
          have hU_inf_Ap₁ : U ⊓ A.subspace p₁ = U₁ :=
            le_antisymm ((inf_le_inf_left U hAp₁_le).trans_eq hq.2.2.2)
              (le_inf (hq.2.2.2 ▸ inf_le_left) hq.1.1)
          have hU_bot : U ⊓ annihilatorSubspace f = ⊥ := by
            have h1 : U ⊓ (annihilatorSubspace f ⊓ A.subspace p) = U ⊓ annihilatorSubspace f := by
              rw [inf_comm (annihilatorSubspace f), ← inf_assoc, inf_of_le_left hq.2.1]
            rw [← h1, ← le_bot_iff, ← hq.1.2.1]
            calc U ⊓ (annihilatorSubspace f ⊓ A.subspace p)
                ≤ U ⊓ (U₁ ⊔ (annihilatorSubspace f ⊓ A.subspace p)) ⊓ annihilatorSubspace f :=
                  le_inf (inf_le_inf_left U le_sup_right) (inf_le_right.trans inf_le_left)
              _ = U₁ ⊓ annihilatorSubspace f := by rw [hq.2.2.2]
          refine ⟨hq.2.1, hU_bot, fun q hqp hqbp ↦ ?_⟩
          rcases eq_or_lt_of_le hqp with rfl | hq_lt
          · rw [inf_of_le_left hq.2.1, hq.2.2.1, hU₁_dim]; have : p₁.1 ≤ q.1 := le_of_lt hp₁_lt
            omega
          · have hqp₁ : q ≤ p₁ := by
              by_contra hnot; exact hno_between q (lt_of_not_ge hnot) hq_lt hqbp
            have heq : U ⊓ A.subspace q = U₁ ⊓ A.subspace q := by
              rw [← hU_inf_Ap₁, inf_assoc, inf_of_le_right (A.mono hqp₁)]
            rw [heq]; exact hq.1.2.2 q hqp₁ hqbp
        · rintro ⟨U₁, U⟩ hq
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          have hAp₁_le : A.subspace p₁ ≤ U₁ ⊔ (annihilatorSubspace f ⊓ A.subspace p) := by
            rw [← (isValidPrefix_finrank_and_sup_eq hf hp₁_bp hq.1).2]
            exact sup_le_sup_left (inf_le_inf_left _ (A.mono (le_of_lt hp₁_lt))) U₁
          ext1
          · exact le_antisymm ((inf_le_inf_left U hAp₁_le).trans_eq hq.2.2.2)
              (le_inf (hq.2.2.2 ▸ inf_le_left) hq.1.1)
          · rfl
      rw [hbij, Finset.card_sigma]
      have hfiber :
          ∀ U₁ ∈ Finset.univ.filter (IsValidPrefix A f p₁),
            (Finset.univ.filter
              (fun U : Submodule F V ↦
                U ≤ A.subspace p ∧ Module.finrank F U = Module.finrank F U₁ + (p.1 - p₁.1) ∧
                  U ⊓ (U₁ ⊔ (annihilatorSubspace f ⊓ A.subspace p)) = U₁)).card =
              Fintype.card F ^ ((α p - (p.1 + 1)) * (p.1 - p₁.1)) := by
        intro U₁ hU₁
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU₁
        have hU₁_dim := (isValidPrefix_finrank_and_sup_eq hf hp₁_bp hU₁).1
        set a := U₁ ⊔ (annihilatorSubspace f ⊓ A.subspace p)
        have haP : a ≤ A.subspace p :=
          sup_le (hU₁.1.trans (A.mono (le_of_lt hp₁_lt))) inf_le_right
        have hU₁_inf : U₁ ⊓ (annihilatorSubspace f ⊓ A.subspace p) = ⊥ := by
          rw [← le_bot_iff, ← hU₁.2.1]; exact inf_le_inf_left U₁ inf_le_left
        have ha_dim : Module.finrank F a = (p₁.1 + 1) + (α p - (p.1 + 1)) := by
          have hmod := Submodule.finrank_sup_add_finrank_inf_eq U₁
            (annihilatorSubspace f ⊓ A.subspace p)
          rwa [hU₁_inf, finrank_bot, add_zero, hU₁_dim,
            ((isSchubertDecomposable_iff A f).mp hf).2 p hp] at hmod
        rw [card_le_and_finrank_eq_add_and_inf_eq (A.subspace p) a U₁ le_sup_left haP (p.1 - p₁.1),
          A.finrank_subspace p, ha_dim, hU₁_dim]
        have := α.index_add_one_le p; have : p₁.1 < p.1 := hp₁_lt
        have hsub1 : α p - (p₁.1 + 1 + (α p - (p.1 + 1))) = p.1 - p₁.1 := by omega
        have hsub2 : p₁.1 + 1 + (α p - (p.1 + 1)) - (p₁.1 + 1) = α p - (p.1 + 1) := by omega
        rw [hsub1, hsub2, qBinom_self, one_mul]
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul,
        ih p₁.1 (hpn ▸ hp₁_lt) p₁ rfl hp₁_bp, ← pow_add]
      congr 1
      have hpart :
          Finset.univ.filter (· ≤ p) =
            Finset.univ.filter (· ≤ p₁) ∪
              Finset.univ.filter (fun i : Fin ℓ ↦ p₁ < i ∧ i ≤ p) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        exact ⟨fun hip ↦ (le_or_gt i p₁).imp_right fun hgt ↦ ⟨hgt, hip⟩,
          fun h ↦ h.elim (fun hle ↦ hle.trans (le_of_lt hp₁_lt)) And.right⟩
      have hdisj :
          Disjoint (Finset.univ.filter (· ≤ p₁))
            (Finset.univ.filter (fun i : Fin ℓ ↦ p₁ < i ∧ i ≤ p)) := by
        refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
        exact not_lt_of_ge hi1 hi2.1
      rw [hpart, Finset.sum_union hdisj]; congr 1
      have hconst :
          ∀ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ p₁ < i ∧ i ≤ p),
            α i - (i.1 + 1) = α p - (p.1 + 1) := fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact (α.eq_add_of_forall_not_isBlockEndpoint hi.2
          (fun k hki hkp ↦ hno_between k (lt_of_lt_of_le hi.1 hki) hkp)).2
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]; congr 1
      have hcard_union := Finset.card_union_of_disjoint hdisj
      rw [← hpart, card_filter_le_fin p, card_filter_le_fin p₁] at hcard_union; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hno : ∀ q : Fin ℓ, q < p → ¬ α.IsBlockEndpoint q := fun q hqp hqbp ↦ by
        have : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqp, hqbp⟩
        rw [hS] at this; exact Finset.notMem_empty q this
      have hfilter_eq :
          Finset.univ.filter (IsValidPrefix A f p) =
            Finset.univ.filter
              (fun U : Submodule F V ↦
                U ≤ A.subspace p ∧
                  Module.finrank F U = Module.finrank F (⊥ : Submodule F V) + (p.1 + 1) ∧
                  U ⊓ (annihilatorSubspace f ⊓ A.subspace p) = ⊥) := by
        ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, finrank_bot, zero_add]
        refine ⟨fun hU ↦ ⟨hU.1, (isValidPrefix_finrank_and_sup_eq hf hp hU).1, ?_⟩,
          fun ⟨hUP, hUdim, hUbot⟩ ↦ ⟨hUP, ?_, fun q hqp hqbp ↦ ?_⟩⟩
        · rw [← inf_assoc, hU.2.1, bot_inf_eq]
        · rw [← inf_of_le_left hUP, inf_assoc, inf_comm (A.subspace p), hUbot]
        · rcases eq_or_lt_of_le hqp with rfl | hlt
          · rw [inf_of_le_left hUP, hUdim]
          · exact (hno q hlt hqbp).elim
      rw [hfilter_eq,
        card_le_and_finrank_eq_add_and_inf_eq
          (A.subspace p) (annihilatorSubspace f ⊓ A.subspace p) ⊥ bot_le inf_le_right (p.1 + 1),
        A.finrank_subspace p, ((isSchubertDecomposable_iff A f).mp hf).2 p hp,
        finrank_bot, Nat.sub_zero]
      have := α.index_add_one_le p
      have hsub : α p - (α p - (p.1 + 1)) = p.1 + 1 := by omega
      rw [hsub, qBinom_self, one_mul]; congr 1
      have hconst :
          ∀ i ∈ Finset.univ.filter (· ≤ p), α i - (i.1 + 1) = α p - (p.1 + 1) := fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact (α.eq_add_of_forall_not_isBlockEndpoint hi (fun k _ hkp ↦ hno k hkp)).2
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, card_filter_le_fin p,
        mul_comm]

/-- Over a finite field $F$ of cardinality $q$, the Hamming weight of the Schubert codeword
`schubertEval A b hℓ f` associated to any Schubert decomposable $f \in \bigwedge^{m-\ell} V$ is
$q^{\delta(\alpha)}$. -/
theorem hammingNorm_schubertEval_of_isSchubertDecomposable [Fintype F] [DecidableEq F]
    [FiniteDimensional F V] {ℓ m : ℕ} {α : DimensionSeq ℓ m} (A : PartialFlag F V α)
    (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m) {f : ⋀[F]^(m - ℓ) V}
    (hf : IsSchubertDecomposable A f) :
    hammingNorm (schubertEval A b hℓ f) = Fintype.card F ^ α.delta := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  rw [hammingNorm, Finset.filter_congr_decidable]
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ1
  · let L₀ : schubertVariety A :=
      ⟨Grassmannian.defaultZero F V, (mem_schubertVariety_iff A _).mpr fun i ↦ Fin.elim0 i⟩
    have hsub : Subsingleton (Grassmannian F 0 V) := Grassmannian.subsingleton_zero
    have heq :
        Finset.univ.filter (fun L : schubertVariety A ↦ schubertEval A b hℓ f L ≠ 0) = {L₀} := by
      ext L
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        schubertEval_apply, ne_eq,
        evalOnBasis_pluckerRep_eq_zero_iff_of_isDecomposable b hℓ hf.isDecomposable, not_not]
      refine ⟨fun _ ↦ Subtype.ext (hsub.elim L.1 L₀.1), fun h ↦ ?_⟩
      rw [h]; simp [L₀]
    rw [heq, Finset.card_singleton, DimensionSeq.delta_def]; simp
  · let last : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt hℓ1 Nat.one_pos⟩
    have hlast_bp : α.IsBlockEndpoint last := α.isBlockEndpoint_last hℓ1
    have hbij :
        (Finset.univ.filter (fun L : schubertVariety A ↦ schubertEval A b hℓ f L ≠ 0)).card =
          (Finset.univ.filter (IsValidPrefix A f last)).card := by
      refine Finset.card_bij' (fun L _ ↦ L.1.submodule)
        (fun U hU ↦
          have hU' : IsValidPrefix A f last U := (Finset.mem_filter.mp hU).2
          have hdim : Module.finrank F U = ℓ := by
            have h1 := (isValidPrefix_finrank_and_sup_eq hf hlast_bp hU').1
            dsimp [last] at h1; omega
          ⟨mkGrassmannian U hdim,
            (mem_schubertVariety_iff_isBlockEndpoint A _).mpr fun q hq ↦
              hU'.2.2 q (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt q.2)) hq⟩)
        ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      · intro L hL
        rw [Finset.mem_filter] at hL ⊢
        have h1 : evalOnBasis b hℓ f (pluckerRep L.1) ≠ 0 := by
          simpa [schubertEval_apply] using hL.2
        rw [ne_eq, evalOnBasis_pluckerRep_eq_zero_iff_of_isDecomposable b hℓ hf.isDecomposable L.1,
          not_not, inf_comm] at h1
        exact ⟨Finset.mem_univ _, le_last_of_mem_schubertVariety L.2 hℓ1, h1,
          fun q _ _ ↦ (mem_schubertVariety_iff A L.1).mp L.2 q⟩
      · intro U hU
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [schubertEval_apply, ne_eq,
          evalOnBasis_pluckerRep_eq_zero_iff_of_isDecomposable b hℓ hf.isDecomposable,
          not_not, submodule_mkGrassmannian, inf_comm]
        exact (Finset.mem_filter.mp hU).2.2.1
    have huniv : Finset.univ.filter (· ≤ last) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2)
    rw [hbij, card_isValidPrefix A hf last.1 last rfl hlast_bp, huniv, ← DimensionSeq.delta_def]

/-- **Codeword-weight counterexample for printed Definition 2.1 (`main.tex:178`)**: over any
finite field $\mathbb{F}_q$ with basis $b_0, b_1, b_2, b_3$ of $V$, taking $\ell = 2$, $m = 4$,
$\alpha = (1, 3) \in I(2, 4)$ ($u = 1$, $p_1 = 1$, $p_2 = 2$), the coordinate flag $A$ with
$A_1 = \langle b_0 \rangle$ and $A_2 = \langle b_0, b_1, b_2 \rangle$, and
$f = b_1 \wedge b_2 \in \bigwedge^2 V$, $f$ is completely decomposable and satisfies
$\dim(V_f \cap A_{p_i}) = \alpha_{p_i} - p_i$ at every interior block endpoint ($i = 1, \dots, u$),
yet $c_f = 0 \in C_\alpha(2, 4)$ has Hamming weight $0 \ne q^{\delta(\alpha)} = q$. -/
theorem counterexample_def21_omits_last_zero_codeword [Fintype F] [DecidableEq F]
    [FiniteDimensional F V] (b : Module.Basis (Fin 4) F V) :
    let α : DimensionSeq 2 4 :=
      ⟨![1, 3], fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide,
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
    ∃ A : PartialFlag F V α,
      let f : ⋀[F]^(4 - 2) V := exteriorPower.ιMulti F (4 - 2) ![b 1, b 2]
      IsDecomposable f ∧
        (∀ p : Fin 2, p.1 + 1 < 2 → α.IsBlockEndpoint p →
          Module.finrank F ↥(annihilatorSubspace f ⊓ A.subspace p) = α p - (p.1 + 1)) ∧
        schubertEval A b (by decide : 2 ≤ 4) f = 0 ∧
        hammingNorm (schubertEval A b (by decide : 2 ≤ 4) f) = 0 ∧
        hammingNorm (schubertEval A b (by decide : 2 ≤ 4) f) ≠ Fintype.card F ^ α.delta := by
  let α : DimensionSeq 2 4 :=
    ⟨![1, 3], fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  let S : Fin 2 → Finset (Fin 4) := fun i ↦ Finset.univ.filter (fun j : Fin 4 ↦ j.1 < α i)
  have hcard : ∀ i : Fin 2, (S i).card = α i := fun i ↦ by fin_cases i <;> decide
  have hfin : ∀ T : Finset (Fin 4),
      Module.finrank F (Submodule.span F (b '' (T : Set (Fin 4)))) = T.card := fun T ↦ by
    have himg : b '' (T : Set (Fin 4)) = Set.range (fun j : T ↦ b j.1) := by ext x; simp
    have hli : LinearIndependent F (fun j : T ↦ b j.1) :=
      b.linearIndependent.comp Subtype.val Subtype.val_injective
    rw [himg, finrank_span_eq_card hli, Fintype.card_coe]
  let A : PartialFlag F V α :=
    { subspace := fun i ↦ Submodule.span F (b '' (S i : Set (Fin 4)))
      finiteDimensional := inferInstance
      mono := fun _ _ hij ↦ Submodule.span_mono (Set.image_mono fun j hj ↦ by
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact lt_of_lt_of_le hj (α.strictMono.monotone hij))
      finrank_subspace := fun i ↦ (hfin (S i)).trans (hcard i) }
  let idx : Fin 2 → Fin 4 := ![1, 2]
  have hidx_inj : Function.Injective idx := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [idx]
  have hli : LinearIndependent F (b ∘ idx) := b.linearIndependent.comp idx hidx_inj
  let f : ⋀[F]^(4 - 2) V := exteriorPower.ιMulti F (4 - 2) (b ∘ idx)
  have hf_eq : f = exteriorPower.ιMulti F (4 - 2) ![b 1, b 2] := by
    congr 1
  have hf_dec : IsDecomposable f := isDecomposable_ιMulti_of_linearIndependent hli
  have hf_ann : annihilatorSubspace f = Submodule.span F (b '' ({1, 2} : Finset (Fin 4))) := by
    rw [annihilatorSubspace_ιMulti hli]
    congr 1; ext x; simp only [Set.mem_range, Function.comp_apply, Set.mem_image, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> [exact ⟨1, Or.inl rfl, rfl⟩; exact ⟨2, Or.inr rfl, rfl⟩]
    · rintro ⟨j, rfl | rfl, rfl⟩ <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  have hf_le_A1 : annihilatorSubspace f ≤ A.subspace ⟨1, by decide⟩ := by
    rw [hf_ann]
    refine Submodule.span_mono (Set.image_mono fun j hj ↦ ?_)
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hj with rfl | rfl <;> decide
  have hzero : schubertEval A b (by decide : 2 ≤ 4) f = 0 := by
    ext L
    simp only [schubertEval_apply, Pi.zero_apply,
      evalOnBasis_pluckerRep_eq_zero_iff_of_isDecomposable b (by decide : 2 ≤ 4) hf_dec]
    have hL_le : L.1.submodule ≤ A.subspace ⟨1, by decide⟩ :=
      le_last_of_mem_schubertVariety L.2 (by decide)
    have hsup_le : annihilatorSubspace f ⊔ L.1.submodule ≤ A.subspace ⟨1, by decide⟩ :=
      sup_le hf_le_A1 hL_le
    have hsup_dim :
        Module.finrank F ↥(annihilatorSubspace f ⊔ L.1.submodule) ≤ 3 := by
      calc Module.finrank F ↥(annihilatorSubspace f ⊔ L.1.submodule)
          ≤ Module.finrank F (A.subspace ⟨1, by decide⟩) := Submodule.finrank_mono hsup_le
        _ = 3 := (A.finrank_subspace ⟨1, by decide⟩).trans (by decide)
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (annihilatorSubspace f) L.1.submodule
    rw [hf_dec.finrank_annihilatorSubspace, L.1.finrank_submodule] at hmod
    intro hbot
    rw [hbot, finrank_bot, add_zero] at hmod
    omega
  refine ⟨A, ?_⟩
  rw [← hf_eq]
  refine ⟨hf_dec, fun p hp _ ↦ ?_, hzero, ?_, ?_⟩
  · have hp0 : p = 0 := Fin.ext (by omega)
    subst hp0
    have hbot : annihilatorSubspace f ⊓ A.subspace 0 = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hx1, hx2⟩
      rw [hf_ann] at hx1
      have hrepr : ∀ k : Fin 4, b.repr x k = 0 := fun k ↦ by
        have h1 : x ∈ Submodule.span F (b '' ({1, 2} : Finset (Fin 4))) := hx1
        have h2 : x ∈ Submodule.span F (b '' (S 0 : Set (Fin 4))) := hx2
        have hsub1 : ∀ y ∈ Submodule.span F (b '' ({1, 2} : Finset (Fin 4))),
            ∀ r : Fin 4, r ∉ ({1, 2} : Finset (Fin 4)) → b.repr y r = 0 := by
          intro y hy
          induction hy using Submodule.span_induction with
          | mem z hz =>
            rcases hz with ⟨j, hj, rfl⟩
            intro r hr; rw [b.repr_self]; exact Finsupp.single_eq_of_ne (fun h ↦ hr (h ▸ hj))
          | zero => intro r _; simp
          | add _ _ _ _ ih1 ih2 => intro r hr; simp [ih1 r hr, ih2 r hr]
          | smul c _ _ ih => intro r hr; simp [ih r hr]
        have hsub2 : ∀ y ∈ Submodule.span F (b '' (S 0 : Set (Fin 4))),
            ∀ r : Fin 4, r ∉ S 0 → b.repr y r = 0 := by
          intro y hy
          induction hy using Submodule.span_induction with
          | mem z hz =>
            rcases hz with ⟨j, hj, rfl⟩
            intro r hr; rw [b.repr_self]; exact Finsupp.single_eq_of_ne (fun h ↦ hr (h ▸ hj))
          | zero => intro r _; simp
          | add _ _ _ _ ih1 ih2 => intro r hr; simp [ih1 r hr, ih2 r hr]
          | smul c _ _ ih => intro r hr; simp [ih r hr]
        fin_cases k
        · exact hsub1 x h1 0 (by decide)
        · exact hsub2 x h2 1 (by decide)
        · exact hsub2 x h2 2 (by decide)
        · exact hsub1 x h1 3 (by decide)
      exact b.repr.injective (Finsupp.ext fun k ↦ by simpa using hrepr k)
    rw [hbot, finrank_bot]; decide
  · rw [hzero, hammingNorm_zero]
  · rw [hzero, hammingNorm_zero]
    exact (pow_ne_zero α.delta Fintype.card_pos.ne').symm

end SchubertDecomposableWeight

end Papers.arxiv_2609_04916
