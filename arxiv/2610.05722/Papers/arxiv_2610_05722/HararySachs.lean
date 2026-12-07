module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Wu, S. Lu, X. Dong, "A sharp upper bound
   on the number of spanning forests of regular graphs", arXiv:2610.05722v1,
   https://arxiv.org/abs/2610.05722v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05722.CyclePermutations

/-!
# Harary–Sachs Determinant Expansion

This module proves the Harary–Sachs determinant expansion for the characteristic polynomial
$\det(x I - A(G))$ of a finite simple graph $G$ as a signed, weighted sum over valid
cycle-matching pairs $(M, \mathcal{Q})$, together with an explicit determinant witness on $K_3$.

## Main declarations

- `Papers.«arxiv-2610.05722».det_smul_one_sub_adjMatrix_eq`: the Harary–Sachs determinant
  expansion $\det(x I - A(G)) = \sum_{(M, \mathcal{Q})} (-1)^{|M| + |\mathcal{Q}|}
  2^{|\mathcal{Q}|} x^{|V| - 2|M| - \sum_{C \in \mathcal{Q}} |C|}$.
- `Papers.«arxiv-2610.05722».det_smul_one_sub_adjMatrix_top_fin_three`: explicit evaluation
  $\det(x I - A(K_3)) = x^3 - 3x - 2$.

## Source correspondence

Corresponds to the Harary–Sachs determinant expansion (Section 2, `eq:4`) in `arXiv:2610.05722`
(`arXiv:2610.05722`
`A_sharp_upper_bound_on_the_number_of_spanning_forests_of_regular_graphs.tex`).

-/

public section

namespace Papers.arxiv_2610_05722

open Matrix SimpleGraph

/-! ### Harary–Sachs Determinant Expansion -/

section HararySachs

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def toCycleMatchingPair (G : SimpleGraph V) (σ : Equiv.Perm V) :
    Finset (Sym2 V) × Finset (SimpleCycle G) := by
  classical
  exact ((σ.cycleFactorsFinset.filter (fun c ↦ c.support.card = 2)).biUnion
      (fun c ↦ c.support.image (fun u ↦ s(u, c u))),
    σ.cycleFactorsFinset.biUnion fun c ↦
      if h : c ∈ σ.cycleFactorsFinset ∧ 3 ≤ c.support.card ∧
          ∀ u ∈ c.support, G.Adj u (c u) then
        {permCycleToSimpleCycle (Equiv.Perm.mem_cycleFactorsFinset_iff.mp h.1).1 h.2.1 h.2.2}
      else ∅)

private lemma mem_toCycleMatchingPair_fst_iff {G : SimpleGraph V} {σ : Equiv.Perm V}
    {e : Sym2 V} :
    e ∈ (toCycleMatchingPair G σ).1 ↔ ¬ e.IsDiag ∧ swapOfEdge e ∈ σ.cycleFactorsFinset := by
  simp only [toCycleMatchingPair, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
  refine ⟨?_, fun ⟨hnd, hm⟩ ↦ Sym2.ind (fun u v hnd hm ↦ by
      rw [Sym2.mk_isDiag_iff] at hnd
      rw [swapOfEdge_apply_mk] at hm
      exact ⟨Equiv.swap u v, ⟨hm, by rw [Equiv.Perm.support_swap hnd, Finset.card_pair hnd]⟩,
        u, by simp [hnd], by simp⟩) e hnd hm⟩
  rintro ⟨c, ⟨hm, h2⟩, u, hu, rfl⟩
  refine ⟨by simpa [Sym2.mk_isDiag_iff] using (Equiv.Perm.mem_support.mp hu).symm, ?_⟩
  rw [swapOfEdge_apply_mk]
  rwa [← isCycle_eq_swap_of_card_two (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hm).1 h2 hu]

private lemma mem_toCycleMatchingPair_snd_iff {G : SimpleGraph V} {σ : Equiv.Perm V}
    {C : SimpleCycle G} :
    C ∈ (toCycleMatchingPair G σ).2 ↔
      ∃ (c : Equiv.Perm V) (hc : c ∈ σ.cycleFactorsFinset) (h3 : 3 ≤ c.support.card)
        (hadj : ∀ u ∈ c.support, G.Adj u (c u)),
        permCycleToSimpleCycle (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1 h3 hadj = C := by
  classical
  simp only [toCycleMatchingPair, Finset.mem_biUnion]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, _, hc⟩
    split_ifs at hc with h
    · rw [Finset.mem_singleton] at hc
      exact ⟨c, h.1, h.2.1, h.2.2, hc.symm⟩
    · simp at hc
  · rintro ⟨c, hc, h3, hadj, rfl⟩
    refine ⟨c, hc, ?_⟩
    split_ifs with h
    · exact Finset.mem_singleton.mpr rfl
    · exact (h ⟨hc, h3, hadj⟩).elim

private lemma isValidCycleMatchingPair_toCycleMatchingPair {G : SimpleGraph V}
    {σ : Equiv.Perm V} (hσ : σ ∈ detPerms G) :
    IsValidCycleMatchingPair G (toCycleMatchingPair G σ).1 (toCycleMatchingPair G σ).2 := by
  have hadj := mem_detPerms_iff.mp hσ
  have hcadj : ∀ c ∈ σ.cycleFactorsFinset, ∀ u ∈ c.support, G.Adj u (c u) := fun c hc u hu ↦ by
    rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u hu]
    exact hadj u (Equiv.Perm.mem_cycleFactorsFinset_support_le hc hu)
  have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
  rw [isValidCycleMatchingPair_iff]
  refine ⟨⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne ↦ ?_⟩, fun C₁ h₁ C₂ h₂ hne ↦ ?_, ?_⟩
  · obtain ⟨hnd, hm⟩ := mem_toCycleMatchingPair_fst_iff.mp he
    induction e using Sym2.ind with
    | _ u v =>
      rw [Sym2.mk_isDiag_iff] at hnd
      rw [swapOfEdge_apply_mk] at hm
      simpa [Equiv.swap_apply_left] using hcadj (Equiv.swap u v) hm u (by simp [hnd])
  · obtain ⟨h1, hm₁⟩ := mem_toCycleMatchingPair_fst_iff.mp (Finset.mem_coe.mp h₁)
    obtain ⟨h2, hm₂⟩ := mem_toCycleMatchingPair_fst_iff.mp (Finset.mem_coe.mp h₂)
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    exact Finset.disjoint_left.mp (hdisj hm₁ hm₂ fun hEq ↦ hne <|
      sym2_eq_of_toFinset_eq <| by
        rw [← support_swapOfEdge h1, ← support_swapOfEdge h2, hEq]).disjoint_support
      (by rwa [support_swapOfEdge h1, Sym2.mem_toFinset])
      (by rwa [support_swapOfEdge h2, Sym2.mem_toFinset])
  · obtain ⟨c₁, hm₁, h3₁, ha₁, rfl⟩ := mem_toCycleMatchingPair_snd_iff.mp (Finset.mem_coe.mp h₁)
    obtain ⟨c₂, hm₂, h3₂, ha₂, rfl⟩ := mem_toCycleMatchingPair_snd_iff.mp (Finset.mem_coe.mp h₂)
    simp only [Function.onFun, permCycleToSimpleCycle_vertexFinset]
    exact (hdisj hm₁ hm₂ fun hEq ↦ hne (by subst hEq; rfl)).disjoint_support
  · rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv₁
    obtain ⟨C, hC, hvC⟩ := Finset.mem_biUnion.mp hv₂
    obtain ⟨hnd, hme⟩ := mem_toCycleMatchingPair_fst_iff.mp he
    obtain ⟨c, hmc, h3, ha, rfl⟩ := mem_toCycleMatchingPair_snd_iff.mp hC
    rw [permCycleToSimpleCycle_vertexFinset] at hvC
    rw [← support_swapOfEdge hnd] at hve
    exact Finset.disjoint_left.mp (hdisj hme hmc fun hEq ↦ by
      have := card_support_swapOfEdge hnd; rw [hEq] at this; omega).disjoint_support hve hvC

private lemma card_fiber_toCycleMatchingPair {G : SimpleGraph V}
    {p : Finset (Sym2 V) × Finset (SimpleCycle G)} (hp : p ∈ validCycleMatchingPairs G) :
    ((detPerms G).filter (fun σ ↦ toCycleMatchingPair G σ = p)).card = 2 ^ p.2.card := by
  obtain ⟨M, Q⟩ := p
  have hMQ := mem_validCycleMatchingPairs_iff.mp hp
  dsimp only at hMQ ⊢
  let base : SimpleCycle G → Equiv.Perm V := fun C ↦ (exists_permCycle_of_simpleCycle C).choose
  have hbase : ∀ C, ∃ (hc : (base C).IsCycle) (h3 : 3 ≤ (base C).support.card)
      (hadj : ∀ u ∈ (base C).support, G.Adj u (base C u)),
      permCycleToSimpleCycle hc h3 hadj = C := fun C ↦
    (exists_permCycle_of_simpleCycle C).choose_spec
  let orientA : Finset (SimpleCycle G) → SimpleCycle G → Equiv.Perm V :=
    fun A C ↦ if C ∈ A then (base C)⁻¹ else base C
  have horientA : ∀ A, ∀ C ∈ Q, ∃ (hc : (orientA A C).IsCycle)
      (h3 : 3 ≤ (orientA A C).support.card)
      (hadj : ∀ u ∈ (orientA A C).support, G.Adj u (orientA A C u)),
      permCycleToSimpleCycle hc h3 hadj = C := fun A C _ ↦ by
    obtain ⟨hc, h3, hadj, hCeq⟩ := hbase C
    by_cases hCA : C ∈ A
    · simp only [orientA, hCA, ↓reduceIte]
      have hadj_inv : ∀ u ∈ (base C)⁻¹.support, G.Adj u ((base C)⁻¹ u) := fun u hu ↦ by
        have hcu : (base C)⁻¹ u ∈ (base C)⁻¹.support := Equiv.Perm.apply_mem_support.mpr hu
        rw [Equiv.Perm.support_inv] at hcu
        simpa using (hadj ((base C)⁻¹ u) hcu).symm
      refine ⟨hc.inv, by simpa using h3, hadj_inv, ?_⟩
      rw [permCycleToSimpleCycle_inv hc h3 hadj hadj_inv, hCeq]
    · simp only [orientA, hCA, ↓reduceIte]; exact ⟨hc, h3, hadj, hCeq⟩
  have hbuild_ex : ∀ A : Finset (SimpleCycle G), ∃ σ ∈ detPerms G,
      σ.cycleFactorsFinset = M.image swapOfEdge ∪ Q.image (orientA A) ∧
      toCycleMatchingPair G σ = (M, Q) := fun A ↦ by
    let s : Finset (Equiv.Perm V) := M.image swapOfEdge ∪ Q.image (orientA A)
    have hnd : ∀ e ∈ M, ¬ e.IsDiag := fun e he ↦
      G.not_isDiag_of_mem_edgeSet (hMQ.isMatchingSet.1 he)
    have hsw : ∀ e ∈ M, (swapOfEdge e).support = e.toFinset :=
      fun e he ↦ support_swapOfEdge (hnd e he)
    have hcs : ∀ C ∈ Q, (orientA A C).support = simpleCycleVertexFinset C := fun C hC ↦ by
      obtain ⟨hc, h3, hadj, hCeq⟩ := horientA A C hC
      conv_rhs => rw [← hCeq]
      rw [permCycleToSimpleCycle_vertexFinset]
    have hcyc : ∀ c ∈ s, c.IsCycle := fun c hc ↦ by
      simp only [s, Finset.mem_union, Finset.mem_image] at hc
      rcases hc with ⟨e, he, rfl⟩ | ⟨C, hC, rfl⟩
      · exact isCycle_swapOfEdge (hnd e he)
      · exact (horientA A C hC).choose
    have hdisj : (s : Set (Equiv.Perm V)).Pairwise Equiv.Perm.Disjoint :=
        fun c₁ hc₁ c₂ hc₂ hne ↦ by
      rw [Equiv.Perm.disjoint_iff_disjoint_support]
      simp only [Finset.mem_coe, s, Finset.mem_union, Finset.mem_image] at hc₁ hc₂
      rcases hc₁ with ⟨e₁, he₁, rfl⟩ | ⟨C₁, hC₁, rfl⟩ <;>
        rcases hc₂ with ⟨e₂, he₂, rfl⟩ | ⟨C₂, hC₂, rfl⟩
      · rw [hsw e₁ he₁, hsw e₂ he₂, Finset.disjoint_left]
        intro v hv₁ hv₂
        exact Set.disjoint_left.mp (hMQ.isMatchingSet.2 he₁ he₂ fun h ↦ hne (by rw [h]))
          (Sym2.mem_toFinset.mp hv₁) (Sym2.mem_toFinset.mp hv₂)
      · rw [hsw e₁ he₁, hcs C₂ hC₂]
        exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ Finset.disjoint_left.mp hMQ.disjoint
          (Finset.mem_biUnion.mpr ⟨e₁, he₁, hv₁⟩)
          (Finset.mem_biUnion.mpr ⟨C₂, hC₂, hv₂⟩)
      · rw [hcs C₁ hC₁, hsw e₂ he₂]
        exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ Finset.disjoint_left.mp hMQ.disjoint
          (Finset.mem_biUnion.mpr ⟨e₂, he₂, hv₂⟩)
          (Finset.mem_biUnion.mpr ⟨C₁, hC₁, hv₁⟩)
      · rw [hcs C₁ hC₁, hcs C₂ hC₂]
        exact hMQ.pairwiseDisjoint hC₁ hC₂ fun h ↦ hne (by rw [h])
    let σ : Equiv.Perm V := s.noncommProd id (hdisj.mono' fun _ _ h ↦ h.commute)
    have hcf : σ.cycleFactorsFinset = s :=
      Equiv.Perm.cycleFactorsFinset_eq_finset.mpr ⟨hcyc, hdisj, rfl⟩
    have hσ_det : σ ∈ detPerms G := mem_detPerms_iff.mpr fun u hu ↦ by
      obtain ⟨c, hc, huc⟩ := Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hu
      rw [← (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u huc]
      rw [hcf] at hc; simp only [s, Finset.mem_union, Finset.mem_image] at hc
      rcases hc with ⟨e, he, rfl⟩ | ⟨C, hC, rfl⟩
      · exact adj_swapOfEdge (hMQ.isMatchingSet.1 he) huc
      · exact (horientA A C hC).choose_spec.choose_spec.choose u huc
    refine ⟨σ, hσ_det, hcf, Prod.ext ?_ ?_⟩
    · ext e; rw [mem_toCycleMatchingPair_fst_iff, hcf]
      simp only [s, Finset.mem_union, Finset.mem_image]
      refine ⟨?_, fun he ↦ ⟨hnd e he, Or.inl ⟨e, he, rfl⟩⟩⟩
      rintro ⟨he_nd, ⟨e', he', hEq⟩ | ⟨C, hC, hEq⟩⟩
      · exact (sym2_eq_of_toFinset_eq <| (hsw e' he').symm.trans
          (by rw [hEq, support_swapOfEdge he_nd])) ▸ he'
      · have h2 := card_support_swapOfEdge he_nd; rw [← hEq] at h2
        have h3 := (horientA A C hC).choose_spec.choose; omega
    · ext C; rw [mem_toCycleMatchingPair_snd_iff]
      refine ⟨?_, fun hC ↦ ?_⟩
      · rintro ⟨c, hc_mem, h3, hadj, rfl⟩
        have hcs_mem : c ∈ s := hcf ▸ hc_mem
        simp only [s, Finset.mem_union, Finset.mem_image] at hcs_mem
        rcases hcs_mem with ⟨e, he, rfl⟩ | ⟨C', hC', rfl⟩
        · have h2 := card_support_swapOfEdge (hnd e he); omega
        · obtain ⟨hc', h3', hadj', hCeq⟩ := horientA A C' hC'
          have hgoal : permCycleToSimpleCycle
              (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_mem).1 h3 hadj = C' := by
            have he1 : permCycleToSimpleCycle
                (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_mem).1 h3 hadj =
                permCycleToSimpleCycle hc' h3' hadj' :=
              SimpleCycle.ext (by simp only [permCycleToSimpleCycle_edges])
            exact he1.trans hCeq
          rwa [hgoal]
      · obtain ⟨hc, h3, hadj, hCeq⟩ := horientA A C hC
        have hmem_s : orientA A C ∈ σ.cycleFactorsFinset := by
          rw [hcf]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hC)
        refine ⟨orientA A C, hmem_s, h3, hadj, ?_⟩
        exact (SimpleCycle.ext (by simp only [permCycleToSimpleCycle_edges])).trans hCeq
  let build : Finset (SimpleCycle G) → Equiv.Perm V := fun A ↦ (hbuild_ex A).choose
  have hbuild : ∀ A, build A ∈ detPerms G ∧
      (build A).cycleFactorsFinset = M.image swapOfEdge ∪ Q.image (orientA A) ∧
      toCycleMatchingPair G (build A) = (M, Q) := fun A ↦ (hbuild_ex A).choose_spec
  rw [← Finset.card_powerset Q]; symm
  refine Finset.card_nbij build
    (fun A _ ↦ Finset.mem_filter.mpr ⟨(hbuild A).1, (hbuild A).2.2⟩) ?_ ?_
  · intro A₁ hA₁ A₂ hA₂ hEq
    have hmem_iff : ∀ A, ∀ C ∈ Q, (base C)⁻¹ ∈ (build A).cycleFactorsFinset ↔ C ∈ A :=
      fun A C hC ↦ by
        rw [(hbuild A).2.1]; simp only [Finset.mem_union, Finset.mem_image]
        refine ⟨?_, fun hCA ↦ Or.inr ⟨C, hC, by simp [orientA, hCA]⟩⟩
        rintro (⟨e, he, hE⟩ | ⟨C', hC', hE⟩)
        · have h2 :=
            card_support_swapOfEdge (G.not_isDiag_of_mem_edgeSet (hMQ.isMatchingSet.1 he))
          obtain ⟨_, h3, _, _⟩ := hbase C; rw [hE, Equiv.Perm.support_inv] at h2; omega
        · obtain ⟨_, _, _, hC'eq⟩ := horientA A C' hC'
          obtain ⟨hc, h3, _, hCeq⟩ := hbase C
          have hCeq' : C' = C := by
            by_contra hne
            have hd := hMQ.pairwiseDisjoint hC' hC hne
            dsimp only [Function.onFun] at hd
            have h1 : simpleCycleVertexFinset C' = (orientA A C').support := by
              conv_lhs => rw [← hC'eq]
              rw [permCycleToSimpleCycle_vertexFinset]
            have h2 : simpleCycleVertexFinset C = (base C)⁻¹.support := by
              conv_lhs => rw [← hCeq]
              rw [permCycleToSimpleCycle_vertexFinset, Equiv.Perm.support_inv]
            rw [h1, h2, hE] at hd
            exact not_disjoint_self_of_pos (by rw [Equiv.Perm.support_inv]; omega) hd
          subst hCeq'
          by_contra hnot
          simp only [orientA, hnot, ↓reduceIte] at hE
          have hsq : base C' * base C' = 1 := by nth_rw 1 [hE]; exact inv_mul_cancel _
          have hle := Nat.le_of_dvd zero_lt_two
            (hc.orderOf ▸ orderOf_dvd_of_pow_eq_one (by rwa [sq]))
          omega
    ext C; by_cases hC : C ∈ Q
    · rw [← hmem_iff A₁ C hC, ← hmem_iff A₂ C hC, hEq]
    · simp [show C ∉ A₁ from fun h ↦ hC (Finset.mem_powerset.mp hA₁ h),
        show C ∉ A₂ from fun h ↦ hC (Finset.mem_powerset.mp hA₂ h)]
  · intro σ hσ
    obtain ⟨hσ_mem, hto⟩ := Finset.mem_filter.mp hσ
    have hto₁ : (toCycleMatchingPair G σ).1 = M := congrArg Prod.fst hto
    have hto₂ : (toCycleMatchingPair G σ).2 = Q := congrArg Prod.snd hto
    let A := Q.filter (fun C ↦ (base C)⁻¹ ∈ σ.cycleFactorsFinset)
    refine ⟨A, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    have hcf_eq : (build A).cycleFactorsFinset = σ.cycleFactorsFinset := by
      rw [(hbuild A).2.1]; ext c; simp only [Finset.mem_union, Finset.mem_image]
      refine ⟨?_, fun hc ↦ ?_⟩
      · rintro (⟨e, he, rfl⟩ | ⟨C, hC, rfl⟩)
        · exact (mem_toCycleMatchingPair_fst_iff.mp (hto₁ ▸ he)).2
        · by_cases hCA : C ∈ A
          · simp only [orientA, hCA, ↓reduceIte]; exact (Finset.mem_filter.mp hCA).2
          · simp only [orientA, hCA, ↓reduceIte]
            obtain ⟨c', hc', h3', hadj', hCeq⟩ :=
              mem_toCycleMatchingPair_snd_iff.mp (hto₂ ▸ hC)
            obtain ⟨hbc, hb3, hbadj, hbC⟩ := hbase C
            rcases (permCycleToSimpleCycle_eq_iff _ h3' hadj' hbc hb3 hbadj).mp
              (hCeq.trans hbC.symm) with rfl | rfl
            · exact hc'
            · exact (hCA (Finset.mem_filter.mpr ⟨hC, hc'⟩)).elim
      · have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
        have h2le := hcyc.two_le_card_support
        by_cases h2 : c.support.card = 2
        · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
          have hsw : swapOfEdge s(u, c u) = c := by
            rw [swapOfEdge_apply_mk]
            exact (isCycle_eq_swap_of_card_two hcyc h2 hu).symm
          exact Or.inl ⟨s(u, c u), hto₁ ▸ mem_toCycleMatchingPair_fst_iff.mpr
            ⟨by simpa [Sym2.mk_isDiag_iff] using (Equiv.Perm.mem_support.mp hu).symm,
              by rwa [hsw]⟩, hsw⟩
        · have hadjc : ∀ u ∈ c.support, G.Adj u (c u) := fun u hu ↦ by
            rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u hu]
            exact (mem_detPerms_iff.mp hσ_mem) u
              (Equiv.Perm.mem_cycleFactorsFinset_support_le hc hu)
          let C := permCycleToSimpleCycle hcyc (by omega) hadjc
          have hC : C ∈ Q :=
            hto₂ ▸ mem_toCycleMatchingPair_snd_iff.mpr ⟨c, hc, by omega, hadjc, rfl⟩
          refine Or.inr ⟨C, hC, ?_⟩
          obtain ⟨hbc, hb3, hbadj, hbC⟩ := hbase C
          rcases (permCycleToSimpleCycle_eq_iff hcyc (by omega) hadjc hbc hb3 hbadj).mp
              hbC.symm with heq | heq
          · have hnot : C ∉ A := fun hm' ↦ by
              have hinv : (base C)⁻¹ ∈ σ.cycleFactorsFinset := (Finset.mem_filter.mp hm').2
              have hne : (base C)⁻¹ ≠ c := fun h ↦ by
                have hsq : c * c = 1 := by nth_rw 1 [← h, ← heq]; exact inv_mul_cancel _
                have hle := Nat.le_of_dvd zero_lt_two
                  (hcyc.orderOf ▸ orderOf_dvd_of_pow_eq_one (by rwa [sq]))
                omega
              have hd :=
                (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hinv hc hne).disjoint_support
              rw [Equiv.Perm.support_inv, ← heq] at hd
              exact not_disjoint_self_of_pos (by omega) hd
            simp only [orientA, hnot, ↓reduceIte]; exact heq.symm
          · have hmemA : C ∈ A := Finset.mem_filter.mpr ⟨hC, heq ▸ hc⟩
            simp only [orientA, hmemA, ↓reduceIte, heq]
    rw [← Equiv.Perm.cycleFactorsFinset_noncommProd (build A),
      ← Equiv.Perm.cycleFactorsFinset_noncommProd σ]
    congr 1

private lemma cycleFactors_and_support_of_toCycleMatchingPair {G : SimpleGraph V}
    {σ : Equiv.Perm V} (hσ : σ ∈ detPerms G) :
    σ.cycleFactorsFinset.card =
        (toCycleMatchingPair G σ).1.card + (toCycleMatchingPair G σ).2.card ∧
      σ.support.card = 2 * (toCycleMatchingPair G σ).1.card +
        ∑ C ∈ (toCycleMatchingPair G σ).2, C.length := by
  have hadj := mem_detPerms_iff.mp hσ
  have hcadj : ∀ c ∈ σ.cycleFactorsFinset, ∀ u ∈ c.support, G.Adj u (c u) :=
      fun c hc u hu ↦ by
    rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u hu]
    exact hadj u (Equiv.Perm.mem_cycleFactorsFinset_support_le hc hu)
  let F₂ := σ.cycleFactorsFinset.filter (fun c ↦ c.support.card = 2)
  let F₃ := σ.cycleFactorsFinset.filter (fun c ↦ 3 ≤ c.support.card)
  have hdisjF : Disjoint F₂ F₃ := Finset.disjoint_left.mpr fun c h₂ h₃ ↦ by
    have := (Finset.mem_filter.mp h₂).2; have := (Finset.mem_filter.mp h₃).2; omega
  have hpart : σ.cycleFactorsFinset = F₂ ∪ F₃ := by
    ext c; simp only [F₂, F₃, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hc ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have h2le := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
    by_cases h2 : c.support.card = 2
    · exact Or.inl ⟨hc, h2⟩
    · exact Or.inr ⟨hc, by omega⟩
  have hM_card : (toCycleMatchingPair G σ).1.card = F₂.card :=
    Finset.card_nbij (fun e ↦ swapOfEdge e)
      (fun e he ↦ by
        obtain ⟨hnd, hm⟩ := mem_toCycleMatchingPair_fst_iff.mp he
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hm, card_support_swapOfEdge hnd⟩))
      (fun e₁ h₁ e₂ h₂ hEq ↦ sym2_eq_of_toFinset_eq <| by
        dsimp only at hEq
        rw [← support_swapOfEdge (mem_toCycleMatchingPair_fst_iff.mp h₁).1,
          ← support_swapOfEdge (mem_toCycleMatchingPair_fst_iff.mp h₂).1, hEq])
      (fun c hc ↦ by
        obtain ⟨hm, hc2⟩ := Finset.mem_filter.mp hc
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
        have hswap := isCycle_eq_swap_of_card_two
          (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hm).1 hc2 hu
        exact ⟨s(u, c u), Finset.mem_coe.mpr (mem_toCycleMatchingPair_fst_iff.mpr
          ⟨by simpa [Sym2.mk_isDiag_iff] using (Equiv.Perm.mem_support.mp hu).symm,
            by rw [swapOfEdge_apply_mk, ← hswap]; exact hm⟩),
          (swapOfEdge_apply_mk u (c u)).trans hswap.symm⟩)
  let invCyc : SimpleCycle G → Equiv.Perm V := fun C ↦
    if hC : C ∈ (toCycleMatchingPair G σ).2 then
      (mem_toCycleMatchingPair_snd_iff.mp hC).choose
    else 1
  have hinvCyc : ∀ C (hC : C ∈ (toCycleMatchingPair G σ).2),
      ∃ (hc : invCyc C ∈ σ.cycleFactorsFinset) (h3 : 3 ≤ (invCyc C).support.card)
        (hc_adj : ∀ u ∈ (invCyc C).support, G.Adj u ((invCyc C) u)),
        permCycleToSimpleCycle
          (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1 h3 hc_adj = C :=
    fun C hC ↦ by
      simp only [invCyc, hC, ↓reduceDIte]
      exact (mem_toCycleMatchingPair_snd_iff.mp hC).choose_spec
  have hbij_mem : ∀ C ∈ (toCycleMatchingPair G σ).2, invCyc C ∈ (F₃ : Set (Equiv.Perm V)) :=
    fun C hC ↦ by
      obtain ⟨hc, h3, _, _⟩ := hinvCyc C hC
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hc, h3⟩)
  have hbij_inj : Set.InjOn invCyc (toCycleMatchingPair G σ).2 := fun C₁ h₁ C₂ h₂ hEq ↦ by
    obtain ⟨_, _, _, hC₁⟩ := hinvCyc C₁ h₁
    obtain ⟨_, _, _, hC₂⟩ := hinvCyc C₂ h₂
    rw [← hC₁, ← hC₂]
    exact SimpleCycle.ext
      (by rw [permCycleToSimpleCycle_edges, permCycleToSimpleCycle_edges, hEq])
  have hbij_surj : ∀ c ∈ F₃, ∃ C ∈ (toCycleMatchingPair G σ).2, invCyc C = c := fun c hc ↦ by
    obtain ⟨hmc, h3⟩ := Finset.mem_filter.mp hc
    have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hmc).1
    let C := permCycleToSimpleCycle hcyc h3 (hcadj c hmc)
    have hC : C ∈ (toCycleMatchingPair G σ).2 :=
      mem_toCycleMatchingPair_snd_iff.mpr ⟨c, hmc, h3, hcadj c hmc, rfl⟩
    obtain ⟨hmc', h3', hadj', hCeq⟩ := hinvCyc C hC
    refine ⟨C, hC, ?_⟩
    rcases (permCycleToSimpleCycle_eq_iff _ h3' hadj' hcyc h3 (hcadj c hmc)).mp hCeq with
      h | h
    · exact h
    · exfalso
      have hne : invCyc C ≠ c := fun heq ↦ by
        have hsq : c * c = 1 := by nth_rw 1 [← heq, h]; exact inv_mul_cancel _
        have hle := Nat.le_of_dvd zero_lt_two
          (hcyc.orderOf ▸ orderOf_dvd_of_pow_eq_one (by rwa [sq]))
        omega
      have hd :=
        (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hmc' hmc hne).disjoint_support
      rw [h, Equiv.Perm.support_inv] at hd
      exact not_disjoint_self_of_pos (by omega) hd
  have hQ_sum : ∑ C ∈ (toCycleMatchingPair G σ).2, C.length = ∑ c ∈ F₃, c.support.card :=
    Finset.sum_nbij invCyc hbij_mem hbij_inj
      (fun c hc ↦ let ⟨C, hC, hEq⟩ := hbij_surj c hc; ⟨C, Finset.mem_coe.mpr hC, hEq⟩)
      fun C hC ↦ by
        obtain ⟨_, _, _, hCeq⟩ := hinvCyc C hC
        conv_lhs => rw [← hCeq]
        rw [permCycleToSimpleCycle_length]
  have hQ_card : (toCycleMatchingPair G σ).2.card = F₃.card :=
    Finset.card_nbij invCyc hbij_mem hbij_inj
      fun c hc ↦ let ⟨C, hC, hEq⟩ := hbij_surj c hc; ⟨C, Finset.mem_coe.mpr hC, hEq⟩
  have hsupp_sum : σ.support.card = ∑ c ∈ F₂, c.support.card + ∑ c ∈ F₃, c.support.card := by
    have hsupp : σ.support = σ.cycleFactorsFinset.biUnion Equiv.Perm.support :=
      Finset.ext fun _ ↦ by
        rw [Finset.mem_biUnion,
          Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset]
    rw [hsupp, Finset.card_biUnion (fun _ h₁ _ h₂ hne ↦
        (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ h₁ h₂ hne).disjoint_support),
      hpart, Finset.sum_union hdisjF]
  have hF₂_sum : ∑ c ∈ F₂, c.support.card = 2 * F₂.card := by
    rw [Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp hc).2,
      Finset.sum_const, smul_eq_mul, mul_comm]
  exact ⟨by rw [hpart, Finset.card_union_of_disjoint hdisjF, hM_card, hQ_card],
    by rw [hsupp_sum, hF₂_sum, ← hM_card, ← hQ_sum]⟩

/-- **Harary–Sachs Determinant Expansion**: for any finite simple graph `G`,
`det (x • I - A(G))` expands as the signed weighted sum over valid cycle-matching pairs `(M, Q)`
of `(-1) ^ (|M| + |Q|) * 2 ^ |Q| * x ^ (|V| - 2 |M| - ∑ C ∈ Q, |C|)`. -/
theorem det_smul_one_sub_adjMatrix_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℝ) :
    (x • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).det =
      ∑ p ∈ validCycleMatchingPairs G,
        (-1 : ℝ) ^ (p.1.card + p.2.card) * (2 : ℝ) ^ p.2.card *
          x ^ (Fintype.card V - 2 * p.1.card - ∑ C ∈ p.2, C.length) := by
  rw [det_smul_one_sub_adjMatrix_eq_sum_detPerms,
    ← Finset.sum_fiberwise_of_maps_to (g := toCycleMatchingPair G)
      (t := validCycleMatchingPairs G)
      (fun σ hσ ↦ mem_validCycleMatchingPairs_iff.mpr
        (isValidCycleMatchingPair_toCycleMatchingPair hσ))]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hterm : ∀ σ ∈ (detPerms G).filter (fun σ ↦ toCycleMatchingPair G σ = p),
      (-1 : ℝ) ^ σ.cycleFactorsFinset.card * x ^ (Fintype.card V - σ.support.card) =
      (-1 : ℝ) ^ (p.1.card + p.2.card) *
        x ^ (Fintype.card V - 2 * p.1.card - ∑ C ∈ p.2, C.length) := fun σ hσ ↦ by
    obtain ⟨hdet, hto⟩ := Finset.mem_filter.mp hσ
    obtain ⟨hc, hs⟩ := cycleFactors_and_support_of_toCycleMatchingPair hdet
    rw [hc, hs, hto, Nat.sub_sub]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    card_fiber_toCycleMatchingPair hp, Nat.cast_pow, Nat.cast_ofNat]
  ring

end HararySachs

/-- Explicit Harary–Sachs determinant evaluation on $K_3$:
$\det(xI - A(K_3)) = x^3 - 3x - 2$. -/
theorem det_smul_one_sub_adjMatrix_top_fin_three (x : ℝ) :
    (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).det =
      x ^ 3 - 3 * x - 2 := by
  rw [Matrix.det_fin_three]
  simp [Matrix.sub_apply, Matrix.smul_apply]
  ring

end Papers.arxiv_2610_05722
