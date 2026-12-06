module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "On two conjectures on
   triangulations of 2-manifolds", arXiv:2608.06863, https://arxiv.org/abs/2608.06863. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06863.TopologicalBridge

import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Papers.arxiv_2608_06863.KleinBottleRealization

/-!
# Proof of Chen and Lawrencenko's Second Conjecture

Complete formalization of Section 3 and Section 5 of
John M. Campbell, *On two conjectures on triangulations of 2-manifolds* (`arXiv:2608.06863`):
every finite simplicial triangulation $T$ of a connected, closed $2$-manifold $M$ admits a cyclic
face coloration using at most $|V(T)| + C(M)$ colors, where $K_M = 18(1 + |\chi(M)|)$ and
$C(M) = K_M^2 + 3 K_M$, and consequently $\limsup_{|V(T)| \to \infty} \xi(T) / |V(T)| = 1$.

## Main declarations

- `Papers.arxiv_2608_06863.sum_faceDegree_eq_six_mul_sub_eulerChar`: handshaking identity
  $\sum_{v} d(v) = 6(|V(T)| - \chi(T))$ (Eq. (10)).
- `Papers.arxiv_2608_06863.ncard_highDegreeVertices_le_campbellKappa`: high-degree vertex count
  bound $|H(T)| \le K_M$ (Eq. (14)).
- `Papers.arxiv_2608_06863.exists_isCyclicColoration_of_isClosedSurfaceTriangulation`,
  `Papers.arxiv_2608_06863.cyclicChromaticNumber_le_natCard_add_campbellBound`,
  `Papers.arxiv_2608_06863.cyclicChromaticNumber_le_natCard_add_campbellBound_of_chartedSpace`,
  and `cyclicChromaticNumber_le_natCard_add_campbellBound_of_isTopologicalSurface`
  (Theorem 1, $\xi(T) \le |V(T)| + C(M)$ for both combinatorial closed surface triangulations and
  topological triangulations (`IsTriangulationOf M T`)).
- `Papers.arxiv_2608_06863.ManifoldTriangulation`,
  `Papers.arxiv_2608_06863.limsup_le_one_of_eulerChar_eq`,
  `Papers.arxiv_2608_06863.limsup_cyclicChromaticNumber_div_eq_one`,
  `Papers.arxiv_2608_06863.limsup_cyclicChromaticNumber_div_kleinBottle_eq_one`:
  asymptotic upper bound $\limsup \le 1$ and exact equality
  $\limsup_{|V(T)| \to \infty} \xi(T) / |V(T)| = 1$ (Eq. (31)).

## Source correspondence

- Section 3 (`TriangulationsV274.tex` lines 191–384):
  - Eq. (10): `sum_faceDegree_eq_six_mul_sub_eulerChar`.
  - Eq. (12), Eq. (13), Eq. (14): `ncard_highDegreeVertices_mul_le`,
    `ncard_highDegreeVertices_le_rat`, `ncard_highDegreeVertices_le_campbellKappa`.
  - Eq. (15), Eq. (16): `card_exceptionalFaces_le_two_mul_choose`,
    `card_exceptionalFaces_le_campbellKappa_mul`.
  - Theorem 1 (Eq. (4)): `exists_isCyclicColoration_of_isClosedSurfaceTriangulation`,
    `cyclicChromaticNumber_le_natCard_add_campbellBound`,
    `cyclicChromaticNumber_le_natCard_add_campbellBound_of_chartedSpace`,
    `cyclicChromaticNumber_le_natCard_add_campbellBound_of_isTopologicalSurface`,
    `exists_const_cyclicChromaticNumber_le`,
    `exists_const_cyclicChromaticNumber_le_of_chartedSpace`,
    `exists_const_cyclicChromaticNumber_le_of_isTopologicalSurface`.
- Section 5 (`TriangulationsV274.tex` lines 525–538):
  - Eq. (31): `limsup_le_one_of_eulerChar_eq`, `limsup_cyclicChromaticNumber_div_eq_one`,
    `limsup_cyclicChromaticNumber_div_of_chartedSpace_eq_one`,
    `limsup_cyclicChromaticNumber_div_kleinBottle_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_06863

open AbstractSimplicialComplex PreAbstractSimplicialComplex

/-! ### 1. Handshaking and high-degree vertex count bounds -/

section HighDegreeBounds

variable {ι : Type*}

/-- Handshaking identity (Eq. (10)): on a closed surface triangulation,
$\sum_{v \in V(T)} d(v) = 6(|V(T)| - \chi(T))$. -/
theorem sum_faceDegree_eq_six_mul_sub_eulerChar [Fintype ι]
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation) :
    ((∑ v : ι, faceDegree K v : ℕ) : ℤ) = 6 * ((Fintype.card ι : ℤ) - K.eulerChar) := by
  have hsum := sum_faceDegree_eq_three_mul_faceCount_two K
  have hf2 := hK.faceCount_two_eq
  rw [K.faceCount_zero_eq_natCard, Nat.card_eq_fintype_card] at hf2
  omega

/-- Product bound (Eq. (12)): $|H(T)| \cdot |V(T)| \le 18(|V(T)| - \chi(T))$. -/
theorem ncard_highDegreeVertices_mul_le [Fintype ι]
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation) :
    ((highDegreeVertices K).ncard * Fintype.card ι : ℤ) ≤
      18 * ((Fintype.card ι : ℤ) - K.eulerChar) := by
  classical
  let Hfin : Finset ι := Finset.univ.filter (· ∈ highDegreeVertices K)
  have hH_ncard : (highDegreeVertices K).ncard = Hfin.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp [Hfin]
  have hstep : Hfin.card * Fintype.card ι ≤ 3 * ∑ v : ι, faceDegree K v := by
    calc
      Hfin.card * Fintype.card ι = ∑ _v ∈ Hfin, Fintype.card ι := by
        rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ Hfin, 3 * faceDegree K v := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hlt : Nat.card ι < 3 * faceDegree K v :=
          mem_highDegreeVertices_iff.mp (Finset.mem_filter.mp hv).2
        rw [Nat.card_eq_fintype_card] at hlt
        omega
      _ = 3 * ∑ v ∈ Hfin, faceDegree K v := by rw [Finset.mul_sum]
      _ ≤ 3 * ∑ v : ι, faceDegree K v :=
        Nat.mul_le_mul_left 3 (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
  have hhand := sum_faceDegree_eq_six_mul_sub_eulerChar hK
  rw [hH_ncard]
  omega

/-- Rational bound (Eq. (13)): $|H(T)| \le 18(1 - \chi(T) / |V(T)|)$. -/
theorem ncard_highDegreeVertices_le_rat [Fintype ι]
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation) :
    ((highDegreeVertices K).ncard : ℚ) ≤
      18 * (1 - (K.eulerChar : ℚ) / (Fintype.card ι : ℚ)) := by
  have h4 : 4 ≤ Fintype.card ι := by
    simpa [Nat.card_eq_fintype_card] using hK.four_le_natCard
  have hVpos : (0 : ℚ) < (Fintype.card ι : ℚ) := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hmul : (((highDegreeVertices K).ncard * Fintype.card ι : ℤ) : ℚ) ≤
      (18 * ((Fintype.card ι : ℤ) - K.eulerChar) : ℚ) := by
    exact_mod_cast ncard_highDegreeVertices_mul_le hK
  push_cast at hmul
  have hdiv : (1 - (K.eulerChar : ℚ) / (Fintype.card ι : ℚ)) * (Fintype.card ι : ℚ) =
      (Fintype.card ι : ℚ) - (K.eulerChar : ℚ) := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hVpos.ne']
  nlinarith

/-- High-degree vertex count bound (Eq. (14)): $|H(T)| \le K_M$. -/
theorem ncard_highDegreeVertices_le_campbellKappa
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation) :
    (highDegreeVertices K).ncard ≤ campbellKappa K.eulerChar := by
  have _ : Finite ι := hK.isSurfaceTriangulation.finite
  let _ := Fintype.ofFinite ι
  have h4 : 4 ≤ Fintype.card ι := by
    simpa [Nat.card_eq_fintype_card] using hK.four_le_natCard
  have hmul := ncard_highDegreeVertices_mul_le hK
  have habs : -K.eulerChar ≤ |K.eulerChar| := neg_le_abs K.eulerChar
  have h1 : (1 : ℤ) ≤ (Fintype.card ι : ℤ) := by omega
  have h2 : (0 : ℤ) ≤ |K.eulerChar| := abs_nonneg K.eulerChar
  have hprod : ((highDegreeVertices K).ncard : ℤ) * (Fintype.card ι : ℤ) ≤
      (campbellKappa K.eulerChar : ℤ) * (Fintype.card ι : ℤ) := by
    rw [campbellKappa_def]
    push_cast
    nlinarith
  have hVpos : (0 : ℤ) < (Fintype.card ι : ℤ) := by omega
  exact_mod_cast le_of_mul_le_mul_right hprod hVpos

end HighDegreeBounds

/-! ### 2. Exceptional faces and three-stage greedy cyclic coloration -/

section GreedyColoring

variable {ι : Type*}

/-- Exceptional faces $\mathcal{E}$: triangular faces containing at least two high-degree
vertices. -/
private def exceptionalFaces [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    [Fintype (Face2 K)] (Hfin : Finset ι) : Finset (Face2 K) :=
  Finset.univ.filter fun σ : Face2 K ↦ 2 ≤ (σ.1 ∩ Hfin).card

private lemma mem_exceptionalFaces_iff [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    [Fintype (Face2 K)] {Hfin : Finset ι} {σ : Face2 K} :
    σ ∈ exceptionalFaces K Hfin ↔ 2 ≤ (σ.1 ∩ Hfin).card := by
  dsimp only [exceptionalFaces]
  simp

/-- Bound (Eq. (15)): $|\mathcal{E}| \le 2 \binom{|H(T)|}{2}$. -/
private lemma card_exceptionalFaces_le_two_mul_choose [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} [Fintype (Face2 K)]
    (hK : K.IsClosedSurfaceTriangulation) (Hfin : Finset ι) :
    (exceptionalFaces K Hfin).card ≤ 2 * Hfin.card.choose 2 := by
  have hex : ∀ σ ∈ exceptionalFaces K Hfin, ∃ p ∈ Hfin.powersetCard 2, p ⊆ σ.1 := by
    intro σ hσ
    have h2 : 2 ≤ (σ.1 ∩ Hfin).card := mem_exceptionalFaces_iff.mp hσ
    obtain ⟨p, hp⟩ := Finset.exists_subset_card_eq h2
    refine ⟨p, Finset.mem_powersetCard.mpr ⟨hp.1.trans Finset.inter_subset_right, hp.2⟩,
      hp.1.trans Finset.inter_subset_left⟩
  choose f hf_mem hf_sub using hex
  have hfib : ∀ p ∈ Hfin.powersetCard 2,
      ((exceptionalFaces K Hfin).filter fun σ ↦
        if h : σ ∈ exceptionalFaces K Hfin then f σ h = p else False).card ≤ 2 := by
    intro p hp
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
    have hsub_set : ↑((exceptionalFaces K Hfin).filter fun σ ↦
        if h : σ ∈ exceptionalFaces K Hfin then f σ h = {u, v} else False) ⊆
        {σ : Face2 K | ({u, v} : Finset ι) ⊆ σ.1} := by
      intro σ hσ
      simp only [Finset.mem_coe, Finset.mem_filter] at hσ
      have hσE : σ ∈ exceptionalFaces K Hfin := hσ.1
      simp only [hσE, ↓reduceDIte] at hσ
      exact hσ.2 ▸ hf_sub σ hσE
    have hle := Set.ncard_le_ncard hsub_set
    rw [Set.ncard_coe_finset] at hle
    exact hle.trans (ncard_faces_containing_pair_le_two hK huv)
  calc
    (exceptionalFaces K Hfin).card
      = ∑ p ∈ Hfin.powersetCard 2, ((exceptionalFaces K Hfin).filter fun σ ↦
          if h : σ ∈ exceptionalFaces K Hfin then f σ h = p else False).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext σ
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          refine ⟨fun hσ ↦ ⟨f σ hσ, hf_mem σ hσ, hσ, ?_⟩,
            fun ⟨_, _, hσ, _⟩ ↦ hσ⟩
          simp [hσ]
        · intro p _ q _ hpq
          rw [Function.onFun, Finset.disjoint_left]
          intro σ h1 h2
          simp only [Finset.mem_filter] at h1 h2
          simp only [h1.1, ↓reduceDIte] at h1
          simp only [h2.1, ↓reduceDIte] at h2
          exact hpq (h1.2.symm.trans h2.2)
    _ ≤ ∑ _p ∈ Hfin.powersetCard 2, 2 := Finset.sum_le_sum hfib
    _ = 2 * Hfin.card.choose 2 := by
        rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, mul_comm]

/-- Bound (Eq. (16)): $|\mathcal{E}| \le K_M(K_M - 1)$. -/
private lemma card_exceptionalFaces_le_campbellKappa_mul [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} [Fintype (Face2 K)]
    (hK : K.IsClosedSurfaceTriangulation) {Hfin : Finset ι}
    (hH_le : Hfin.card ≤ campbellKappa K.eulerChar) :
    (exceptionalFaces K Hfin).card ≤
      campbellKappa K.eulerChar * (campbellKappa K.eulerChar - 1) := by
  have h2choose : 2 * Hfin.card.choose 2 = Hfin.card * (Hfin.card - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self Hfin.card).two_dvd]
  calc
    (exceptionalFaces K Hfin).card ≤ 2 * Hfin.card.choose 2 :=
      card_exceptionalFaces_le_two_mul_choose hK Hfin
    _ = Hfin.card * (Hfin.card - 1) := h2choose
    _ ≤ campbellKappa K.eulerChar * (campbellKappa K.eulerChar - 1) :=
      Nat.mul_le_mul hH_le (Nat.sub_le_sub_right hH_le 1)

/-- Partial cyclic coloring validity on a finite domain of already-colored faces. -/
private def IsPartialCyclicColoring (K : AbstractSimplicialComplex ι) (N : ℕ)
    (dom : Finset (Face2 K)) (c : Face2 K → Fin N) : Prop :=
  ∀ σ₁ ∈ dom, ∀ σ₂ ∈ dom, σ₁ ≠ σ₂ → c σ₁ = c σ₂ → Disjoint σ₁.1 σ₂.1

/-- Extending a partial cyclic coloring greedily along a list `L` of uncolored faces whenever
each step has strictly fewer than `N` non-disjoint previously colored faces. -/
private lemma greedy_extend_list [DecidableEq ι] {K : AbstractSimplicialComplex ι} {N : ℕ}
    (L : List (Face2 K)) (hnd : L.Nodup) :
    ∀ (dom : Finset (Face2 K)) (c : Face2 K → Fin N),
      IsPartialCyclicColoring K N dom c →
      (∀ σ ∈ L, σ ∉ dom) →
      (∀ pre σ post, L = pre ++ σ :: post →
        ((dom ∪ pre.toFinset).filter fun τ ↦ ¬ Disjoint σ.1 τ.1).card < N) →
      ∃ c' : Face2 K → Fin N,
        IsPartialCyclicColoring K N (dom ∪ L.toFinset) c' ∧
        ∀ τ ∈ dom, c' τ = c τ := by
  induction L with
  | nil =>
    intro dom c hc _ _
    exact ⟨c, by simpa using hc, fun _ _ ↦ rfl⟩
  | cons σ tl ih =>
    intro dom c hc hdisj hdeg
    have hnd_cons := List.nodup_cons.mp hnd
    have hσ_not_dom : σ ∉ dom := hdisj σ (List.mem_cons_self ..)
    have hlt : (dom.filter fun τ ↦ ¬ Disjoint σ.1 τ.1).card < N := by
      simpa using hdeg [] σ tl rfl
    let used : Finset (Fin N) := (dom.filter fun τ ↦ ¬ Disjoint σ.1 τ.1).image c
    have hused_lt : used.card < (Finset.univ : Finset (Fin N)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (Finset.card_image_le).trans_lt hlt
    obtain ⟨col, hcol_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
    simp only [Finset.mem_univ, used, Finset.mem_image, Finset.mem_filter, true_and] at hcol_not
    let c₁ : Face2 K → Fin N := fun τ ↦ if τ = σ then col else c τ
    have hc₁ : IsPartialCyclicColoring K N (insert σ dom) c₁ := by
      intro τ₁ hτ₁ τ₂ hτ₂ hne hcol
      rcases Finset.mem_insert.mp hτ₁ with rfl | h1 <;>
        rcases Finset.mem_insert.mp hτ₂ with rfl | h2
      · exact (hne rfl).elim
      · simp only [c₁, ↓reduceIte, hne.symm] at hcol
        by_contra hndis
        exact hcol_not ⟨τ₂, ⟨h2, hndis⟩, hcol.symm⟩
      · simp only [c₁, ↓reduceIte, hne] at hcol
        by_contra hndis
        exact hcol_not ⟨τ₁, ⟨h1, fun hd ↦ hndis hd.symm⟩, hcol⟩
      · have h1ne : τ₁ ≠ σ := fun h ↦ hσ_not_dom (h ▸ h1)
        have h2ne : τ₂ ≠ σ := fun h ↦ hσ_not_dom (h ▸ h2)
        simp only [c₁, h1ne, h2ne, ↓reduceIte] at hcol
        exact hc τ₁ h1 τ₂ h2 hne hcol
    have hdisj' : ∀ τ ∈ tl, τ ∉ insert σ dom := by
      intro τ hτ hm
      rcases Finset.mem_insert.mp hm with rfl | hdom
      · exact hnd_cons.1 hτ
      · exact hdisj τ (List.mem_cons_of_mem σ hτ) hdom
    have hdeg' : ∀ pre τ post, tl = pre ++ τ :: post →
        (((insert σ dom) ∪ pre.toFinset).filter fun ρ ↦ ¬ Disjoint τ.1 ρ.1).card < N := by
      intro pre τ post htl
      have heq_set : (insert σ dom) ∪ pre.toFinset = dom ∪ (σ :: pre).toFinset := by
        ext ρ
        simp
      rw [heq_set]
      exact hdeg (σ :: pre) τ post (by simp [htl])
    obtain ⟨c', hc', hag⟩ := ih hnd_cons.2 (insert σ dom) c₁ hc₁ hdisj' hdeg'
    refine ⟨c', ?_, fun τ hτ ↦ ?_⟩
    · have hunion : (insert σ dom) ∪ tl.toFinset = dom ∪ (σ :: tl).toFinset := by
        ext ρ
        simp
      rwa [← hunion]
    · rw [hag τ (Finset.mem_insert_of_mem hτ)]
      have hne : τ ≠ σ := fun h ↦ hσ_not_dom (h ▸ hτ)
      simp [c₁, hne]

/-- Auxiliary bound: for a face `σ` with `σ.1 ∩ Hfin = {x}` and a vertex `y ∈ Hfin` with `y ≠ x`,
at most `4` faces `τ` with `τ.1 ∩ Hfin = {y}` intersect `σ`. -/
private lemma card_bucket_nonDisjoint_le_four [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} [Fintype (Face2 K)]
    (hK : K.IsClosedSurfaceTriangulation)
    (Hfin : Finset ι) {x y : ι} (hyH : y ∈ Hfin) (hxy : x ≠ y)
    {σ : Face2 K} (hσ : σ.1 ∩ Hfin = {x}) :
    ((Finset.univ.filter fun τ : Face2 K ↦ τ.1 ∩ Hfin = {y}).filter fun τ ↦
      ¬ Disjoint σ.1 τ.1).card ≤ 4 := by
  have hxσ : x ∈ σ.1 := (Finset.mem_inter.mp (hσ ▸ Finset.mem_singleton_self x)).1
  obtain ⟨a, b, _, herase⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_erase_of_mem hxσ, σ.2.2] : (σ.1.erase x).card = 2)
  have hσ_eq : σ.1 = {x, a, b} := by
    rw [← Finset.insert_erase hxσ, herase, Finset.insert_eq]
  have ha_not_H : a ∉ Hfin := fun haH ↦ by
    have hamem : a ∈ σ.1 ∩ Hfin := Finset.mem_inter.mpr ⟨by simp [hσ_eq], haH⟩
    rw [hσ, Finset.mem_singleton] at hamem
    have ha_ne_x : a ≠ x := Finset.ne_of_mem_erase (herase ▸ Finset.mem_insert_self a {b})
    exact ha_ne_x hamem
  have hb_not_H : b ∉ Hfin := fun hbH ↦ by
    have hbmem : b ∈ σ.1 ∩ Hfin := Finset.mem_inter.mpr ⟨by simp [hσ_eq], hbH⟩
    rw [hσ, Finset.mem_singleton] at hbmem
    have hb_ne_x : b ≠ x := Finset.ne_of_mem_erase
      (herase ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    exact hb_ne_x hbmem
  have hya : y ≠ a := fun h ↦ ha_not_H (h ▸ hyH)
  have hyb : y ≠ b := fun h ↦ hb_not_H (h ▸ hyH)
  let Fa : Finset (Face2 K) := Finset.univ.filter fun τ : Face2 K ↦ ({y, a} : Finset ι) ⊆ τ.1
  let Fb : Finset (Face2 K) := Finset.univ.filter fun τ : Face2 K ↦ ({y, b} : Finset ι) ⊆ τ.1
  have hsub : ((Finset.univ.filter fun τ : Face2 K ↦ τ.1 ∩ Hfin = {y}).filter fun τ ↦
      ¬ Disjoint σ.1 τ.1) ⊆ Fa ∪ Fb := by
    intro τ hτ
    obtain ⟨hτ_buck, hndis⟩ := Finset.mem_filter.mp hτ
    have hτy : τ.1 ∩ Hfin = {y} := (Finset.mem_filter.mp hτ_buck).2
    have hyτ : y ∈ τ.1 := (Finset.mem_inter.mp (hτy ▸ Finset.mem_singleton_self y)).1
    have hx_not_τ : x ∉ τ.1 := fun hxτ ↦ by
      have hxH : x ∈ Hfin := (Finset.mem_inter.mp (hσ ▸ Finset.mem_singleton_self x)).2
      have hxmem : x ∈ τ.1 ∩ Hfin := Finset.mem_inter.mpr ⟨hxτ, hxH⟩
      rw [hτy, Finset.mem_singleton] at hxmem
      exact hxy hxmem
    obtain ⟨w, hwσ, hwτ⟩ := Finset.not_disjoint_iff.mp hndis
    rw [hσ_eq] at hwσ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwσ
    rcases hwσ with rfl | rfl | rfl
    · exact (hx_not_τ hwτ).elim
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.insert_subset_iff.mpr ⟨hyτ, Finset.singleton_subset_iff.mpr hwτ⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.insert_subset_iff.mpr ⟨hyτ, Finset.singleton_subset_iff.mpr hwτ⟩⟩)
  have hFa_le : Fa.card ≤ 2 := by
    have hsubA : (Fa : Set (Face2 K)) ⊆ {τ : Face2 K | ({y, a} : Finset ι) ⊆ τ.1} := fun τ hτ ↦
      (Finset.mem_filter.mp (Finset.mem_coe.mp hτ)).2
    have hle := Set.ncard_le_ncard hsubA
    rw [Set.ncard_coe_finset] at hle
    exact hle.trans (ncard_faces_containing_pair_le_two hK hya)
  have hFb_le : Fb.card ≤ 2 := by
    have hsubB : (Fb : Set (Face2 K)) ⊆ {τ : Face2 K | ({y, b} : Finset ι) ⊆ τ.1} := fun τ hτ ↦
      (Finset.mem_filter.mp (Finset.mem_coe.mp hτ)).2
    have hle := Set.ncard_le_ncard hsubB
    rw [Set.ncard_coe_finset] at hle
    exact hle.trans (ncard_faces_containing_pair_le_two hK hyb)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le Fa Fb).trans (by omega))

/-- Ordering helper for concatenated bucket lists: if `L` is strictly increasing and
`L.flatMap f = pre ++ σ :: post` with `σ ∈ f i`, `τ ∈ f j`, `τ ∈ pre`, and `j ≠ i`, then `j < i`. -/
private lemma lt_of_mem_prefix_flatMap {α : Type*} {n : ℕ} {f : Fin n → List α}
    (hdisj : ∀ i j, i ≠ j → ∀ x ∈ f i, x ∉ f j) :
    ∀ {L : List (Fin n)}, L.Pairwise (· < ·) →
      ∀ {pre : List α} {σ : α} {post : List α}, L.flatMap f = pre ++ σ :: post →
        ∀ {i j : Fin n} {τ : α}, σ ∈ f i → τ ∈ f j → τ ∈ pre → j ≠ i → j < i
  | [], _, _, _, _, hsplit, _, _, _, _, _, _, _ => by simp at hsplit
  | k :: ks, hpw, pre, σ, post, hsplit, i, j, τ, hσi, hτj, hτ_pre, hji => by
    rw [List.pairwise_cons] at hpw
    rw [List.flatMap_cons] at hsplit
    by_cases hτk : τ ∈ f k
    · have hjk : j = k := by
        by_contra hne
        exact hdisj j k hne τ hτj hτk
      have hik : i ≠ k := fun h ↦ hji (hjk.trans h.symm)
      have hσ_mem_all : σ ∈ f k ++ ks.flatMap f := by
        rw [hsplit]
        simp
      have hσ_ks : σ ∈ ks.flatMap f :=
        (List.mem_append.mp hσ_mem_all).resolve_left fun hσk ↦ hdisj i k hik σ hσi hσk
      obtain ⟨r, hr_ks, hσr⟩ := List.mem_flatMap.mp hσ_ks
      have hir : i = r := by
        by_contra hne
        exact hdisj i r hne σ hσi hσr
      exact hjk ▸ hir ▸ hpw.1 r hr_ks
    · obtain ⟨pre', hpre_eq⟩ : ∃ pre', pre = f k ++ pre' := by
        have hlen : (f k).length ≤ pre.length := by
          by_contra hlt_len
          have hgt : pre.length < (f k).length := Nat.not_le.mp hlt_len
          have htake : (f k).take pre.length = pre := by
            have := congrArg (List.take pre.length) hsplit
            simpa [List.take_append_of_le_length hgt.le] using this
          have hτ_take : τ ∈ (f k).take pre.length := by
            rw [htake]
            exact hτ_pre
          exact hτk (List.mem_of_mem_take hτ_take)
        refine ⟨pre.drop (f k).length, ?_⟩
        have htake : pre.take (f k).length = f k := by
          have := congrArg (List.take (f k).length) hsplit
          simpa [List.take_append_of_le_length hlen] using this.symm
        conv_lhs => rw [← List.take_append_drop (f k).length pre, htake]
      rw [hpre_eq, List.append_assoc] at hsplit
      have hsplit' := List.append_cancel_left hsplit
      have hτ_pre' : τ ∈ pre' := by
        rw [hpre_eq] at hτ_pre
        exact (List.mem_append.mp hτ_pre).resolve_left hτk
      exact lt_of_mem_prefix_flatMap hdisj hpw.2 hsplit' hσi hτj hτ_pre' hji

/-- Stage 1 coloring: assigns pairwise distinct colors to the exceptional faces `E`. -/
private lemma stageOne_coloring [DecidableEq ι] [Fintype ι]
    {K : AbstractSimplicialComplex ι} [Fintype (Face2 K)]
    (hK : K.IsClosedSurfaceTriangulation) {Hfin : Finset ι}
    (hH_le : Hfin.card ≤ campbellKappa K.eulerChar) :
    ∃ c₁ : Face2 K → Fin (Fintype.card ι + campbellConstant K.eulerChar),
      IsPartialCyclicColoring K (Fintype.card ι + campbellConstant K.eulerChar)
        (exceptionalFaces K Hfin) c₁ := by
  let N := Fintype.card ι + campbellConstant K.eulerChar
  let E := exceptionalFaces K Hfin
  have h4 : 4 ≤ Fintype.card ι := by
    simpa [Nat.card_eq_fintype_card] using hK.four_le_natCard
  have hE_le : E.card ≤ campbellKappa K.eulerChar * (campbellKappa K.eulerChar - 1) :=
    card_exceptionalFaces_le_campbellKappa_mul hK hH_le
  have hE_lt_N : E.card ≤ N := by
    have hsq : campbellKappa K.eulerChar * (campbellKappa K.eulerChar - 1) ≤
        (campbellKappa K.eulerChar) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
    dsimp only [N]
    rw [campbellConstant_def]
    omega
  let eE : E ≃ Fin E.card := (Fintype.equivFin E).trans (finCongr (Fintype.card_coe E))
  refine ⟨fun σ ↦ if h : σ ∈ E then Fin.castLE hE_lt_N (eE ⟨σ, h⟩) else ⟨0, by omega⟩,
    fun σ₁ h₁ σ₂ h₂ hne hcol ↦ ?_⟩
  change (if h : σ₁ ∈ E then Fin.castLE hE_lt_N (eE ⟨σ₁, h⟩) else _) =
    (if h : σ₂ ∈ E then Fin.castLE hE_lt_N (eE ⟨σ₂, h⟩) else _) at hcol
  simp only [show σ₁ ∈ E from h₁, show σ₂ ∈ E from h₂, ↓reduceDIte] at hcol
  exact (hne (congrArg Subtype.val (eE.injective (Fin.castLE_injective hE_lt_N hcol)))).elim

/-- Stage 2 coloring: extends a Stage 1 coloring across all faces containing a unique vertex
in `Hfin`. -/
private lemma stageTwo_coloring [DecidableEq ι] [Fintype ι]
    {K : AbstractSimplicialComplex ι} [Fintype (Face2 K)]
    (hK : K.IsClosedSurfaceTriangulation) {Hfin : Finset ι}
    (hH_le : Hfin.card ≤ campbellKappa K.eulerChar)
    {c₁ : Face2 K → Fin (Fintype.card ι + campbellConstant K.eulerChar)}
    (hc₁ : IsPartialCyclicColoring K (Fintype.card ι + campbellConstant K.eulerChar)
      (exceptionalFaces K Hfin) c₁) :
    ∃ (dom₂ : Finset (Face2 K))
      (c₂ : Face2 K → Fin (Fintype.card ι + campbellConstant K.eulerChar)),
      IsPartialCyclicColoring K (Fintype.card ι + campbellConstant K.eulerChar) dom₂ c₂ ∧
      ∀ σ : Face2 K, σ ∈ dom₂ ↔ 1 ≤ (σ.1 ∩ Hfin).card := by
  let N := Fintype.card ι + campbellConstant K.eulerChar
  let E := exceptionalFaces K Hfin
  have h4 : 4 ≤ Fintype.card ι := by
    simpa [Nat.card_eq_fintype_card] using hK.four_le_natCard
  have hE_le : E.card ≤ campbellKappa K.eulerChar * (campbellKappa K.eulerChar - 1) :=
    card_exceptionalFaces_le_campbellKappa_mul hK hH_le
  let x : Fin Hfin.card ↪ ι :=
    ⟨fun i ↦ (Hfin.equivFin.symm i).1, fun _ _ h ↦ Hfin.equivFin.symm.injective (Subtype.ext h)⟩
  have hx_mem : ∀ i : Fin Hfin.card, x i ∈ Hfin := fun i ↦ (Hfin.equivFin.symm i).2
  let bucket : Fin Hfin.card → Finset (Face2 K) := fun i ↦
    Finset.univ.filter fun σ : Face2 K ↦ σ.1 ∩ Hfin = {x i}
  have hbuck_disj : ∀ i j : Fin Hfin.card, i ≠ j → ∀ σ ∈ (bucket i).toList,
      σ ∉ (bucket j).toList := by
    intro i j hij σ hσi hσj
    have hi_eq := (Finset.mem_filter.mp (Finset.mem_toList.mp hσi)).2
    have hj_eq := (Finset.mem_filter.mp (Finset.mem_toList.mp hσj)).2
    exact hij (x.injective (Finset.singleton_injective (hi_eq.symm.trans hj_eq)))
  let L₂ : List (Face2 K) := (List.finRange Hfin.card).flatMap fun i ↦ (bucket i).toList
  have hL₂_nd : L₂.Nodup :=
    List.nodup_flatMap.mpr ⟨fun _ _ ↦ Finset.nodup_toList _,
      (List.nodup_finRange Hfin.card).pairwise_of_forall_ne fun i _ j _ hij ↦ hbuck_disj i j hij⟩
  have hL₂_disj : ∀ σ ∈ L₂, σ ∉ E := by
    intro σ hσ hE
    obtain ⟨i, _, hσi⟩ := List.mem_flatMap.mp hσ
    have hi_eq := (Finset.mem_filter.mp (Finset.mem_toList.mp hσi)).2
    have h2 : 2 ≤ (σ.1 ∩ Hfin).card := mem_exceptionalFaces_iff.mp hE
    rw [hi_eq, Finset.card_singleton] at h2
    omega
  have hL₂_deg : ∀ pre σ post, L₂ = pre ++ σ :: post →
      ((E ∪ pre.toFinset).filter fun τ ↦ ¬ Disjoint σ.1 τ.1).card < N := by
    intro pre σ post hsplit
    have hσ_mem : σ ∈ L₂ := by rw [hsplit]; simp
    obtain ⟨i, _, hσi⟩ := List.mem_flatMap.mp hσ_mem
    have hσ_buck : σ.1 ∩ Hfin = {x i} := (Finset.mem_filter.mp (Finset.mem_toList.mp hσi)).2
    have hxi_σ : x i ∈ σ.1 := (Finset.mem_inter.mp (hσ_buck ▸ Finset.mem_singleton_self _)).1
    have hσ_not_pre : σ ∉ pre := by
      have hnd_split := hsplit ▸ hL₂_nd
      rw [List.nodup_append] at hnd_split
      intro hmem
      exact hnd_split.2.2 σ hmem σ (List.mem_cons_self ..) rfl
    let SameBucket : Finset (Face2 K) := (bucket i).erase σ
    let PrevBuckets : Finset (Face2 K) :=
      (Finset.univ.filter fun j : Fin Hfin.card ↦ j.1 < i.1).biUnion fun j ↦
        (bucket j).filter fun τ ↦ ¬ Disjoint σ.1 τ.1
    have hcover : ((E ∪ pre.toFinset).filter fun τ ↦ ¬ Disjoint σ.1 τ.1) ⊆
        E ∪ (SameBucket ∪ PrevBuckets) := by
      intro τ hτ
      obtain ⟨hτ_dom, hndis⟩ := Finset.mem_filter.mp hτ
      rcases Finset.mem_union.mp hτ_dom with hE | hpre
      · exact Finset.mem_union_left _ hE
      · refine Finset.mem_union_right _ ?_
        have hτ_pre : τ ∈ pre := List.mem_toFinset.mp hpre
        have hτ_ne : τ ≠ σ := fun h ↦ hσ_not_pre (h ▸ hτ_pre)
        have hτ_L₂ : τ ∈ L₂ := by rw [hsplit]; simp [hτ_pre]
        obtain ⟨j, _, hτj⟩ := List.mem_flatMap.mp hτ_L₂
        have hτ_buck : τ ∈ bucket j := Finset.mem_toList.mp hτj
        by_cases hji : j = i
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hτ_ne, hji ▸ hτ_buck⟩)
        · refine Finset.mem_union_right _ ?_
          have hj_lt_i : j.1 < i.1 :=
            lt_of_mem_prefix_flatMap hbuck_disj (List.pairwise_lt_finRange Hfin.card)
              hsplit hσi hτj hτ_pre hji
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_lt_i⟩,
            Finset.mem_filter.mpr ⟨hτ_buck, hndis⟩⟩
    have hSame_le : SameBucket.card ≤ Fintype.card ι - 2 := by
      have hsub_inc : SameBucket ⊆
          (Finset.univ.filter fun τ : Face2 K ↦ x i ∈ τ.1).erase σ := by
        intro τ hτ
        obtain ⟨hne, hbuck⟩ := Finset.mem_erase.mp hτ
        have hτ_eq := (Finset.mem_filter.mp hbuck).2
        have hxi_τ : x i ∈ τ.1 := (Finset.mem_inter.mp (hτ_eq ▸ Finset.mem_singleton_self _)).1
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi_τ⟩⟩
      have hdeg_eq : (Finset.univ.filter fun τ : Face2 K ↦ x i ∈ τ.1).card =
          faceDegree K (x i) := by
        rw [faceDegree_eq_natCard_face2, Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hσ_in : σ ∈ Finset.univ.filter fun τ : Face2 K ↦ x i ∈ τ.1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi_σ⟩
      have hcrude : faceDegree K (x i) ≤ Fintype.card ι - 1 := by
        simpa [Nat.card_eq_fintype_card] using faceDegree_le_natCard_sub_one hK (x i)
      calc
        SameBucket.card ≤ ((Finset.univ.filter fun τ : Face2 K ↦ x i ∈ τ.1).erase σ).card :=
          Finset.card_le_card hsub_inc
        _ = faceDegree K (x i) - 1 := by rw [Finset.card_erase_of_mem hσ_in, hdeg_eq]
        _ ≤ Fintype.card ι - 2 := by omega
    have hPrev_le : PrevBuckets.card ≤ 4 * campbellKappa K.eulerChar := by
      have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin Hfin.card ↦ j.1 < i.1),
          ((bucket j).filter fun τ ↦ ¬ Disjoint σ.1 τ.1).card ≤ 4 := by
        intro j hj
        have hji : x i ≠ x j := x.injective.ne fun h ↦ by
          have := (Finset.mem_filter.mp hj).2
          rw [h] at this
          omega
        dsimp only [bucket]
        exact card_bucket_nonDisjoint_le_four hK Hfin (hx_mem j) hji hσ_buck
      have hidx_card : (Finset.univ.filter fun j : Fin Hfin.card ↦ j.1 < i.1).card ≤
          campbellKappa K.eulerChar := by
        have hle_all : (Finset.univ.filter fun j : Fin Hfin.card ↦ j.1 < i.1).card ≤
            (Finset.univ : Finset (Fin Hfin.card)).card := Finset.card_le_univ _
        rw [Finset.card_univ, Fintype.card_fin] at hle_all
        exact hle_all.trans hH_le
      calc
        PrevBuckets.card ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin Hfin.card ↦ j.1 < i.1),
            ((bucket j).filter fun τ ↦ ¬ Disjoint σ.1 τ.1).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin Hfin.card ↦ j.1 < i.1), 4 :=
          Finset.sum_le_sum hterm
        _ = (Finset.univ.filter fun j : Fin Hfin.card ↦ j.1 < i.1).card * 4 := by
          rw [Finset.sum_const, smul_eq_mul]
        _ ≤ campbellKappa K.eulerChar * 4 := Nat.mul_le_mul_right 4 hidx_card
        _ = 4 * campbellKappa K.eulerChar := Nat.mul_comm _ _
    have hsq : campbellKappa K.eulerChar * (campbellKappa K.eulerChar - 1) ≤
        (campbellKappa K.eulerChar) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
    have htot : ((E ∪ pre.toFinset).filter fun τ ↦ ¬ Disjoint σ.1 τ.1).card ≤
        E.card + (SameBucket.card + PrevBuckets.card) :=
      (Finset.card_le_card hcover).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have hsub2 : Fintype.card ι - 2 + 2 = Fintype.card ι := by omega
    have hc4 : campbellKappa K.eulerChar * (campbellKappa K.eulerChar - 1) +
        4 * campbellKappa K.eulerChar ≤ campbellConstant K.eulerChar := by
      rw [campbellConstant_def, sq]
      cases campbellKappa K.eulerChar with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.mul_succ]
        omega
    omega
  obtain ⟨c₂, hc₂, _⟩ := greedy_extend_list L₂ hL₂_nd E c₁ hc₁ hL₂_disj hL₂_deg
  refine ⟨E ∪ L₂.toFinset, c₂, hc₂, fun σ ↦ ?_⟩
  simp only [Finset.mem_union, List.mem_toFinset, E, mem_exceptionalFaces_iff]
  refine ⟨fun h ↦ h.elim (fun h2 ↦ by omega) fun hL ↦ ?_, fun h1 ↦ ?_⟩
  · obtain ⟨i, _, hσi⟩ := List.mem_flatMap.mp hL
    have hi_eq := (Finset.mem_filter.mp (Finset.mem_toList.mp hσi)).2
    rw [hi_eq, Finset.card_singleton]
  · rcases eq_or_lt_of_le h1 with heq1 | hge2
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp heq1.symm
      have hvH : v ∈ Hfin := (Finset.mem_inter.mp (hv ▸ Finset.mem_singleton_self v)).2
      refine Or.inr (List.mem_flatMap.mpr ⟨Hfin.equivFin ⟨v, hvH⟩,
        List.mem_finRange _, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)⟩)
      change σ.1 ∩ Hfin = {(Hfin.equivFin.symm (Hfin.equivFin ⟨v, hvH⟩)).1}
      simp [hv]
    · exact Or.inl hge2

/-- Stage 3 coloring: extends a Stage 2 coloring across all remaining faces disjoint from `Hfin`. -/
private lemma stageThree_coloring [DecidableEq ι] [Fintype ι]
    {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) {Hfin : Finset ι}
    (hH_def : ∀ v : ι, v ∈ Hfin ↔ Nat.card ι < 3 * faceDegree K v)
    {dom₂ : Finset (Face2 K)}
    {c₂ : Face2 K → Fin (Fintype.card ι + campbellConstant K.eulerChar)}
    (hc₂ : IsPartialCyclicColoring K (Fintype.card ι + campbellConstant K.eulerChar) dom₂ c₂)
    (hdom₂ : ∀ σ : Face2 K, σ ∈ dom₂ ↔ 1 ≤ (σ.1 ∩ Hfin).card) :
    ∃ c₃ : Face2 K → Fin (Fintype.card ι + campbellConstant K.eulerChar),
      IsCyclicColoration K c₃ := by
  let _ := Fintype.ofFinite (Face2 K)
  let N := Fintype.card ι + campbellConstant K.eulerChar
  have h4 : 4 ≤ Fintype.card ι := by
    simpa [Nat.card_eq_fintype_card] using hK.four_le_natCard
  let rem : Finset (Face2 K) := Finset.univ.filter fun σ : Face2 K ↦ σ.1 ∩ Hfin = ∅
  let L₃ : List (Face2 K) := rem.toList
  have hL₃_nd : L₃.Nodup := Finset.nodup_toList rem
  have hL₃_disj : ∀ σ ∈ L₃, σ ∉ dom₂ := by
    intro σ hσ hdom
    have hrem : σ.1 ∩ Hfin = ∅ := (Finset.mem_filter.mp (Finset.mem_toList.mp hσ)).2
    have h1 : 1 ≤ (σ.1 ∩ Hfin).card := (hdom₂ σ).mp hdom
    rw [hrem, Finset.card_empty] at h1
    omega
  have hL₃_deg : ∀ pre σ post, L₃ = pre ++ σ :: post →
      ((dom₂ ∪ pre.toFinset).filter fun τ ↦ ¬ Disjoint σ.1 τ.1).card < N := by
    intro pre σ post hsplit
    have hσ_mem : σ ∈ L₃ := by rw [hsplit]; simp
    have hrem : σ.1 ∩ Hfin = ∅ := (Finset.mem_filter.mp (Finset.mem_toList.mp hσ_mem)).2
    have hσ_not_pre : σ ∉ pre := by
      have hnd_split := hsplit ▸ hL₃_nd
      rw [List.nodup_append] at hnd_split
      intro hmem
      exact hnd_split.2.2 σ hmem σ (List.mem_cons_self ..) rfl
    have hsub : ((dom₂ ∪ pre.toFinset).filter fun τ ↦ ¬ Disjoint σ.1 τ.1) ⊆
        σ.1.biUnion fun v ↦ (Finset.univ.filter fun τ : Face2 K ↦ v ∈ τ.1).erase σ := by
      intro τ hτ
      obtain ⟨hτ_dom, hndis⟩ := Finset.mem_filter.mp hτ
      have hτ_ne : τ ≠ σ := by
        intro heq
        subst heq
        rcases Finset.mem_union.mp hτ_dom with h2 | hp
        · exact hL₃_disj _ hσ_mem h2
        · exact hσ_not_pre (List.mem_toFinset.mp hp)
      obtain ⟨v, hvσ, hvτ⟩ := Finset.not_disjoint_iff.mp hndis
      exact Finset.mem_biUnion.mpr ⟨v, hvσ,
        Finset.mem_erase.mpr ⟨hτ_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvτ⟩⟩⟩
    have hterm : ∀ v ∈ σ.1, ((Finset.univ.filter fun τ : Face2 K ↦ v ∈ τ.1).erase σ).card * 3 ≤
        Fintype.card ι - 3 := by
      intro v hvσ
      have hv_not_H : v ∉ Hfin := fun hvH ↦ by
        have hvmem : v ∈ σ.1 ∩ Hfin := Finset.mem_inter.mpr ⟨hvσ, hvH⟩
        rw [hrem] at hvmem
        exact Finset.notMem_empty v hvmem
      have hlow : 3 * faceDegree K v ≤ Fintype.card ι := by
        have hnot := (mt (hH_def v).mpr) hv_not_H
        rw [Nat.card_eq_fintype_card] at hnot
        omega
      have hdeg_eq : (Finset.univ.filter fun τ : Face2 K ↦ v ∈ τ.1).card = faceDegree K v := by
        rw [faceDegree_eq_natCard_face2, Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hσ_in : σ ∈ Finset.univ.filter fun τ : Face2 K ↦ v ∈ τ.1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvσ⟩
      rw [Finset.card_erase_of_mem hσ_in, hdeg_eq]
      have h1 : 1 ≤ faceDegree K v := by
        rw [← hdeg_eq]
        exact Finset.card_pos.mpr ⟨σ, hσ_in⟩
      omega
    have hsum3 : ((dom₂ ∪ pre.toFinset).filter fun τ ↦ ¬ Disjoint σ.1 τ.1).card * 3 ≤
        3 * (Fintype.card ι - 3) := by
      calc
        ((dom₂ ∪ pre.toFinset).filter fun τ ↦ ¬ Disjoint σ.1 τ.1).card * 3
          ≤ (σ.1.biUnion fun v ↦
              (Finset.univ.filter fun τ : Face2 K ↦ v ∈ τ.1).erase σ).card * 3 :=
          Nat.mul_le_mul_right 3 (Finset.card_le_card hsub)
        _ ≤ (∑ v ∈ σ.1, ((Finset.univ.filter fun τ : Face2 K ↦ v ∈ τ.1).erase σ).card) * 3 :=
          Nat.mul_le_mul_right 3 Finset.card_biUnion_le
        _ = ∑ v ∈ σ.1, ((Finset.univ.filter fun τ : Face2 K ↦ v ∈ τ.1).erase σ).card * 3 :=
          Finset.sum_mul ..
        _ ≤ ∑ _v ∈ σ.1, (Fintype.card ι - 3) := Finset.sum_le_sum hterm
        _ = 3 * (Fintype.card ι - 3) := by rw [Finset.sum_const, σ.2.2, smul_eq_mul]
    dsimp only [N]
    omega
  obtain ⟨c₃, hc₃, _⟩ := greedy_extend_list L₃ hL₃_nd dom₂ c₂ hc₂ hL₃_disj hL₃_deg
  have hall : dom₂ ∪ L₃.toFinset = Finset.univ := by
    ext σ
    simp only [Finset.mem_univ, iff_true, Finset.mem_union, List.mem_toFinset, hdom₂]
    by_cases h0 : (σ.1 ∩ Hfin).card = 0
    · exact Or.inr (Finset.mem_toList.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, Finset.card_eq_zero.mp h0⟩))
    · exact Or.inl (Nat.one_le_iff_ne_zero.mpr h0)
  rw [hall] at hc₃
  refine ⟨c₃, (isCyclicColoration_iff_disjoint K c₃).mpr fun σ₁ σ₂ hne hcol ↦ ?_⟩
  exact hc₃ σ₁ (Finset.mem_univ σ₁) σ₂ (Finset.mem_univ σ₂) hne hcol

/-- Theorem 1 (constructive coloring): every closed surface triangulation
`K` admits a cyclic coloration using `Nat.card ι + campbellConstant K.eulerChar` colors. -/
theorem exists_isCyclicColoration_of_isClosedSurfaceTriangulation
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation) :
    ∃ c : Face2 K → Fin (Nat.card ι + campbellConstant K.eulerChar), IsCyclicColoration K c := by
  classical
  have _ : Finite ι := hK.isSurfaceTriangulation.finite
  let _ := Fintype.ofFinite ι
  let _ : Fintype (Face2 K) := Subtype.fintype _
  rw [Nat.card_eq_fintype_card]
  let Hfin : Finset ι := Finset.univ.filter (· ∈ highDegreeVertices K)
  have hH_le : Hfin.card ≤ campbellKappa K.eulerChar := by
    have hnc := ncard_highDegreeVertices_le_campbellKappa hK
    have heq : (highDegreeVertices K).ncard = Hfin.card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext v
      simp [Hfin]
    omega
  obtain ⟨c₁, hc₁⟩ := stageOne_coloring hK hH_le
  obtain ⟨dom₂, c₂, hc₂, hdom₂⟩ := stageTwo_coloring hK hH_le hc₁
  exact stageThree_coloring hK
    (fun v ↦ by simp [Hfin, mem_highDegreeVertices_iff]) hc₂ hdom₂

/-- Theorem 1 (Eq. (4)): for every closed surface
triangulation `K`, $\xi(K) \le |V(K)| + C(\chi(K))$ where $C(M) = K_M^2 + 3 K_M$ and
$K_M = 18(1 + |\chi(M)|)$. -/
theorem cyclicChromaticNumber_le_natCard_add_campbellBound
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation) :
    cyclicChromaticNumber K ≤ Nat.card ι + campbellConstant K.eulerChar := by
  have _ : Finite ι := hK.isSurfaceTriangulation.finite
  exact (cyclicChromaticNumber_le_iff K _).mpr
    (exists_isCyclicColoration_of_isClosedSurfaceTriangulation hK)

/-- Corollary of Theorem 1: for any fixed Euler characteristic $\chi_0$, there is a uniform
constant $C$ (depending only on $\chi_0$) such that every closed surface triangulation `K` with
$\chi(K) = \chi_0$ satisfies $\xi(K) \le |V(K)| + C$. -/
theorem exists_const_cyclicChromaticNumber_le (chi : ℤ) :
    ∃ C : ℕ, ∀ {ι : Type*} {K : AbstractSimplicialComplex ι},
      K.IsClosedSurfaceTriangulation → K.eulerChar = chi →
      cyclicChromaticNumber K ≤ Nat.card ι + C :=
  ⟨campbellConstant chi, fun hK hchi ↦
    hchi ▸ cyclicChromaticNumber_le_natCard_add_campbellBound hK⟩

/-- **Theorem 1** (topological closed $2$-manifold formulation with `ChartedSpace`):
for every connected, closed topological $2$-manifold $M$ and every finite simplicial triangulation
`K` of $M$ (`IsTriangulationOf M K`), $\xi(K) \le |V(K)| + C(M)$ where
$C(M) = K_M^2 + 3 K_M$ and $K_M = 18(1 + |\chi(M)|)$. -/
theorem cyclicChromaticNumber_le_natCard_add_campbellBound_of_chartedSpace
    {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    {ι : Type*} {K : AbstractSimplicialComplex ι} (hK : IsTriangulationOf M K) :
    cyclicChromaticNumber K ≤ Nat.card ι + campbellConstant (topEulerChar M) := by
  obtain ⟨_, ⟨e⟩⟩ := isTriangulationOf_iff.mp hK
  rw [← eulerChar_eq_topEulerChar_of_homeomorph e]
  exact cyclicChromaticNumber_le_natCard_add_campbellBound
    (isClosedSurfaceTriangulation_of_homeomorph_chartedSpace e)

/-- **Theorem 1** (topological closed surface formulation with `IsTopologicalSurface`):
for every connected closed topological surface $M$ and every finite simplicial triangulation `K` of
$M$ (`IsTriangulationOf M K`), $\xi(K) \le |V(K)| + C(M)$ where $C(M) = K_M^2 + 3 K_M$ and
$K_M = 18(1 + |\chi(M)|)$. -/
theorem cyclicChromaticNumber_le_natCard_add_campbellBound_of_isTopologicalSurface
    {M : Type*} [TopologicalSpace M] [ConnectedSpace M] [IsTopologicalSurface M]
    {ι : Type*} {K : AbstractSimplicialComplex ι} (hK : IsTriangulationOf M K) :
    cyclicChromaticNumber K ≤ Nat.card ι + campbellConstant (topEulerChar M) := by
  obtain ⟨_, ⟨e⟩⟩ := isTriangulationOf_iff.mp hK
  rw [← eulerChar_eq_topEulerChar_of_homeomorph e]
  exact cyclicChromaticNumber_le_natCard_add_campbellBound
    (isClosedSurfaceTriangulation_of_isTopologicalSurface e)

/-- **Theorem 1** (`ChartedSpace` existential form): for every connected, closed $2$-manifold $M$,
there exists a constant $C$ depending only on $M$ such that every finite simplicial triangulation
`K` of $M$ satisfies $\xi(K) \le |V(K)| + C$. -/
theorem exists_const_cyclicChromaticNumber_le_of_chartedSpace
    (M : Type*) [TopologicalSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] :
    ∃ C : ℕ, ∀ {ι : Type*} {K : AbstractSimplicialComplex ι},
      IsTriangulationOf M K → cyclicChromaticNumber K ≤ Nat.card ι + C :=
  ⟨campbellConstant (topEulerChar M),
    fun hK ↦ cyclicChromaticNumber_le_natCard_add_campbellBound_of_chartedSpace hK⟩

/-- **Theorem 1** (`IsTopologicalSurface` existential form): for every connected closed
topological surface $M$, there exists a constant $C$ depending only on $M$ such that every finite
simplicial triangulation `K` of $M$ satisfies $\xi(K) \le |V(K)| + C$. -/
theorem exists_const_cyclicChromaticNumber_le_of_isTopologicalSurface
    (M : Type*) [TopologicalSpace M] [ConnectedSpace M] [IsTopologicalSurface M] :
    ∃ C : ℕ, ∀ {ι : Type*} {K : AbstractSimplicialComplex ι},
      IsTriangulationOf M K → cyclicChromaticNumber K ≤ Nat.card ι + C :=
  ⟨campbellConstant (topEulerChar M),
    fun hK ↦ cyclicChromaticNumber_le_natCard_add_campbellBound_of_isTopologicalSurface hK⟩

/-- **Theorem 1** (`TauCeti.FiniteCWType` Euler characteristic formulation):
when $M$ carries `[TauCeti.FiniteCWType M]` in the same universe as `ι`, the additive constant
can be written directly using `TauCeti.eulerChar M`. -/
theorem cyclicChromaticNumber_le_natCard_add_campbellBound_of_finiteCWType
    {ι M : Type*} [TopologicalSpace M] [ConnectedSpace M] [IsTopologicalSurface M]
    [TauCeti.FiniteCWType M] {K : AbstractSimplicialComplex ι} (hK : IsTriangulationOf M K)
    (hchi : K.eulerChar = TauCeti.eulerChar M) :
    cyclicChromaticNumber K ≤ Nat.card ι + campbellConstant (TauCeti.eulerChar M) := by
  obtain ⟨_, ⟨e⟩⟩ := isTriangulationOf_iff.mp hK
  rw [← hchi]
  exact cyclicChromaticNumber_le_natCard_add_campbellBound
    (isClosedSurfaceTriangulation_of_isTopologicalSurface e)

end GreedyColoring

/-! ### 3. Asymptotic cyclic chromatic ratio (Eq. (31)) -/

section AsymptoticRatio

/-- Upper bound for Eq. (31): for any sequence of closed surface triangulations with fixed
Euler characteristic $\chi$ and $|V(T_n)| \to \infty$,
$\limsup_{n \to \infty} \xi(T_n) / |V(T_n)| \le 1$. -/
theorem limsup_le_one_of_eulerChar_eq {ι : ℕ → Type*}
    {K : ∀ n, AbstractSimplicialComplex (ι n)}
    (hK : ∀ n, (K n).IsClosedSurfaceTriangulation)
    {chi : ℤ} (hchi : ∀ n, (K n).eulerChar = chi)
    (htend : Filter.Tendsto (fun n ↦ (Nat.card (ι n) : ℝ)) Filter.atTop Filter.atTop) :
    Filter.limsup (fun n ↦ (cyclicChromaticNumber (K n) : ℝ) / (Nat.card (ι n) : ℝ))
      Filter.atTop ≤ 1 := by
  have hbound : ∀ n, (cyclicChromaticNumber (K n) : ℝ) / (Nat.card (ι n) : ℝ) ≤
      1 + (campbellConstant chi : ℝ) / (Nat.card (ι n) : ℝ) := by
    intro n
    have _ : Finite (ι n) := (hK n).isSurfaceTriangulation.finite
    have h4 : 4 ≤ Nat.card (ι n) := (hK n).four_le_natCard
    have hVpos : (0 : ℝ) < (Nat.card (ι n) : ℝ) := by exact_mod_cast (by omega : 0 < Nat.card (ι n))
    have hle : (cyclicChromaticNumber (K n) : ℝ) ≤
        (Nat.card (ι n) : ℝ) + (campbellConstant chi : ℝ) := by
      have hnat := hchi n ▸ cyclicChromaticNumber_le_natCard_add_campbellBound (hK n)
      exact_mod_cast hnat
    rw [div_le_iff₀ hVpos, add_mul, one_mul, div_mul_cancel₀ _ hVpos.ne']
    exact hle
  have htend_rhs : Filter.Tendsto
      (fun n ↦ 1 + (campbellConstant chi : ℝ) / (Nat.card (ι n) : ℝ))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop htend)
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun n ↦ (cyclicChromaticNumber (K n) : ℝ) / (Nat.card (ι n) : ℝ)) := by
    refine ⟨0, fun a ha ↦ ?_⟩
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (Filter.eventually_map.mp ha)
    exact le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hn n le_rfl)
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n ↦ 1 + (campbellConstant chi : ℝ) / (Nat.card (ι n) : ℝ)) :=
    htend_rhs.isBoundedUnder_le
  exact (Filter.limsup_le_limsup (Filter.Eventually.of_forall hbound) hcobdd hbdd).trans_eq
    htend_rhs.limsup_eq

/-- Sigma-type indexing all finite simplicial triangulations of a topological space `M` on canonical
vertex sets `Fin n`, ordered by vertex count `T.1 = n`. -/
@[nolint defsWithUnderscore]
abbrev ManifoldTriangulation (M : Type*) [TopologicalSpace M] : Type _ :=
  Σ n : ℕ, {K : AbstractSimplicialComplex (Fin n) // IsTriangulationOf M K}

private lemma exists_large_subdivision_triangulation
    {M : Type*} [TopologicalSpace M]
    {ι₀ : Type*} {K₀ : AbstractSimplicialComplex ι₀} (hK₀ : IsTriangulationOf M K₀)
    (hclosed₀ : K₀.IsClosedSurfaceTriangulation) :
    ∃ (n₀ d₀ : ℕ), ∀ n : ℕ, ∃ (T : ManifoldTriangulation M),
      T.1 = n₀ + n ∧ d₀ + n ≤ cyclicChromaticNumber T.2.1 := by
  classical
  obtain ⟨hfin₀, ⟨e₀⟩⟩ := isTriangulationOf_iff.mp hK₀
  have : Finite ι₀ := hfin₀
  obtain ⟨v₀⟩ := hclosed₀.isSurfaceTriangulation.nonempty
  obtain ⟨τ₀, hτ₀, _, hcard₀⟩ :=
    hclosed₀.isSurfaceTriangulation.isPure_two.exists_coface (K₀.singleton_mem v₀)
  obtain ⟨a₀, b₀, c₀, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard₀
  refine ⟨Nat.card ι₀, faceDegree K₀ a₀, fun n ↦ ?_⟩
  obtain ⟨K, ⟨eh⟩, hdeg⟩ := exists_stellarEdgeSubdivide_iter K₀ hab hac hbc hτ₀ n
  refine ⟨⟨Nat.card ι₀ + n, K, isTriangulationOf_iff.mpr ⟨inferInstance, ⟨eh.trans e₀⟩⟩⟩,
    rfl, hdeg⟩

private lemma limsup_cyclicChromaticNumber_div_eq_one_aux
    {M : Type*} [TopologicalSpace M]
    (htri : ∀ {n : ℕ} {K : AbstractSimplicialComplex (Fin n)},
      IsTriangulationOf M K → K.IsClosedSurfaceTriangulation)
    {ι₀ : Type*} {K₀ : AbstractSimplicialComplex ι₀} (hK₀ : IsTriangulationOf M K₀)
    (hclosed₀ : K₀.IsClosedSurfaceTriangulation) :
    Filter.limsup
      (fun T : ManifoldTriangulation M ↦ (cyclicChromaticNumber T.2.1 : ℝ) / (T.1 : ℝ))
      (Filter.comap (fun T : ManifoldTriangulation M ↦ T.1) Filter.atTop) = 1 := by
  let F : Filter (ManifoldTriangulation M) :=
    Filter.comap (fun T : ManifoldTriangulation M ↦ T.1) Filter.atTop
  let ratio : ManifoldTriangulation M → ℝ :=
    fun T ↦ (cyclicChromaticNumber T.2.1 : ℝ) / (T.1 : ℝ)
  obtain ⟨n₀, d₀, hsub⟩ := exists_large_subdivision_triangulation hK₀ hclosed₀
  have hnebot : F.NeBot := Filter.comap_neBot fun s hs ↦ by
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hs
    obtain ⟨T, hT1, _⟩ := hsub N
    exact ⟨T, hN T.1 (by omega)⟩
  let C : ℕ := campbellConstant (topEulerChar M)
  have hbound_C : ∀ T : ManifoldTriangulation M, cyclicChromaticNumber T.2.1 ≤ T.1 + C := by
    intro T
    obtain ⟨eT⟩ := (isTriangulationOf_iff.mp T.2.2).2
    have hchi : T.2.1.eulerChar = topEulerChar M := eulerChar_eq_topEulerChar_of_homeomorph eT
    simpa [C, hchi] using cyclicChromaticNumber_le_natCard_add_campbellBound (htri T.2.2)
  have hupper_ev : ∀ᶠ T in F, ratio T ≤ 1 + (C : ℝ) / (T.1 : ℝ) := by
    refine Filter.eventually_comap.mpr ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn T hTn
    have hVpos : (0 : ℝ) < (T.1 : ℝ) := by
      have : 1 ≤ T.1 := hTn ▸ hn
      exact_mod_cast (by omega : 0 < T.1)
    have hle : (cyclicChromaticNumber T.2.1 : ℝ) ≤ (T.1 : ℝ) + (C : ℝ) := by
      exact_mod_cast hbound_C T
    dsimp [ratio]
    rw [div_le_iff₀ hVpos, add_mul, one_mul, div_mul_cancel₀ _ hVpos.ne']
    exact hle
  have hcobdd : F.IsCoboundedUnder (· ≤ ·) ratio := by
    refine ⟨0, fun a ha ↦ ?_⟩
    obtain ⟨T, hT⟩ := (Filter.eventually_map.mp ha).frequently.exists
    exact le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hT
  have hbdd : F.IsBoundedUnder (· ≤ ·) ratio := by
    refine ⟨1 + (C : ℝ), Filter.eventually_map.mpr ?_⟩
    have hT_ge1_ev : ∀ᶠ T in F, 1 ≤ T.1 := by
      refine Filter.eventually_comap.mpr ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn T hTn
      exact hTn ▸ hn
    filter_upwards [hupper_ev, hT_ge1_ev] with T hT_up hT_ge1
    have hT1 : (1 : ℝ) ≤ (T.1 : ℝ) := by exact_mod_cast hT_ge1
    have hdiv : (C : ℝ) / (T.1 : ℝ) ≤ (C : ℝ) := div_le_self (Nat.cast_nonneg C) hT1
    linarith
  have hle_one : Filter.limsup ratio F ≤ 1 := by
    refine (Filter.limsup_le_iff hcobdd hbdd).mpr fun y hy ↦ ?_
    have hypos : 0 < y - 1 := sub_pos.mpr hy
    obtain ⟨N, hN⟩ := exists_nat_gt ((C : ℝ) / (y - 1))
    refine Filter.eventually_comap.mpr ?_
    filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn T hTn
    have hTn1 : 1 ≤ T.1 := le_trans (le_max_right N 1) (hTn ▸ hn)
    have hTnN : (N : ℝ) ≤ (T.1 : ℝ) := by
      exact_mod_cast le_trans (le_max_left N 1) (hTn ▸ hn)
    have hTpos : (0 : ℝ) < (T.1 : ℝ) := by exact_mod_cast (by omega : 0 < T.1)
    have hle : (cyclicChromaticNumber T.2.1 : ℝ) ≤ (T.1 : ℝ) + (C : ℝ) := by
      exact_mod_cast hbound_C T
    have hratio : ratio T ≤ 1 + (C : ℝ) / (T.1 : ℝ) := by
      dsimp [ratio]
      rw [div_le_iff₀ hTpos, add_mul, one_mul, div_mul_cancel₀ _ hTpos.ne']
      exact hle
    have hCdiv : (C : ℝ) / (T.1 : ℝ) < y - 1 := by
      rw [div_lt_iff₀ hTpos]
      have hlt : (C : ℝ) < (y - 1) * (N : ℝ) := by
        rwa [div_lt_iff₀ hypos, mul_comm (N : ℝ)] at hN
      have hle_mul : (y - 1) * (N : ℝ) ≤ (y - 1) * (T.1 : ℝ) :=
        mul_le_mul_of_nonneg_left hTnN hypos.le
      exact hlt.trans_le hle_mul
    linarith
  have hone_le : 1 ≤ Filter.limsup ratio F := by
    refine (Filter.le_limsup_iff hcobdd hbdd).mpr fun y hy ↦ ?_
    have hypos : 0 < 1 - y := sub_pos.mpr hy
    obtain ⟨N, hN⟩ := exists_nat_gt ((n₀ : ℝ) * y / (1 - y))
    rw [Filter.frequently_iff]
    intro s hs
    obtain ⟨N₀, hN₀⟩ := Filter.mem_comap.mp hs
    obtain ⟨M, hM⟩ := Filter.mem_atTop_sets.mp hN₀.1
    let n : ℕ := max N (max M 1)
    obtain ⟨T, hT1, hTdeg⟩ := hsub n
    refine ⟨T, hN₀.2 (hM T.1 (by omega)), ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := le_trans (le_max_right M 1) (le_max_right N _)
      exact_mod_cast (by omega : 0 < n)
    have hTpos : (0 : ℝ) < (T.1 : ℝ) := by
      have : 1 ≤ T.1 := by omega
      exact_mod_cast (by omega : 0 < T.1)
    have hN_lt : (n₀ : ℝ) * y < (1 - y) * (n : ℝ) := by
      have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left N (max M 1)
      have hlt : (n₀ : ℝ) * y < (1 - y) * (N : ℝ) := by
        rwa [div_lt_iff₀ hypos, mul_comm (N : ℝ)] at hN
      exact hlt.trans_le (mul_le_mul_of_nonneg_left hN_le hypos.le)
    have hyn : y * (T.1 : ℝ) < (d₀ + n : ℕ) := by
      have hT_cast : (T.1 : ℝ) = (n₀ : ℝ) + (n : ℝ) := by exact_mod_cast hT1
      have hdn_cast : ((d₀ + n : ℕ) : ℝ) = (d₀ : ℝ) + (n : ℝ) := by push_cast; ring
      have hd0 : (0 : ℝ) ≤ (d₀ : ℝ) := Nat.cast_nonneg d₀
      nlinarith
    have hdeg_cast : ((d₀ + n : ℕ) : ℝ) ≤ (cyclicChromaticNumber T.2.1 : ℝ) := by
      exact_mod_cast hTdeg
    dsimp [ratio]
    rw [lt_div_iff₀ hTpos]
    exact hyn.trans_le hdeg_cast
  exact le_antisymm hle_one hone_le

/-- **Exact asymptotic equality (Section 5, Eq. (31))**:
for every connected, closed topological surface `M` admitting at least one finite simplicial
triangulation,
$$\limsup_{|V(T)| \to \infty} \frac{\xi(T)}{|V(T)|} = 1$$
over all finite simplicial triangulations `T : ManifoldTriangulation M`. -/
theorem limsup_cyclicChromaticNumber_div_eq_one
    {M : Type*} [TopologicalSpace M] [ConnectedSpace M] [IsTopologicalSurface M]
    {ι₀ : Type*} {K₀ : AbstractSimplicialComplex ι₀} (hK₀ : IsTriangulationOf M K₀) :
    Filter.limsup
      (fun T : ManifoldTriangulation M ↦ (cyclicChromaticNumber T.2.1 : ℝ) / (T.1 : ℝ))
      (Filter.comap (fun T : ManifoldTriangulation M ↦ T.1) Filter.atTop) = 1 := by
  obtain ⟨_, ⟨e₀⟩⟩ := isTriangulationOf_iff.mp hK₀
  exact limsup_cyclicChromaticNumber_div_eq_one_aux
    (fun hT ↦ isClosedSurfaceTriangulation_of_isTopologicalSurface
      (isTriangulationOf_iff.mp hT).2.some)
    hK₀ (isClosedSurfaceTriangulation_of_isTopologicalSurface e₀)

/-- **Exact asymptotic equality (`ChartedSpace` formulation, Section 5, Eq. (31))**:
for every connected, closed $2$-manifold `M` (`ChartedSpace (EuclideanSpace ℝ (Fin 2)) M`)
admitting at least one finite simplicial triangulation,
$\limsup_{|V(T)| \to \infty} \xi(T) / |V(T)| = 1$. -/
theorem limsup_cyclicChromaticNumber_div_of_chartedSpace_eq_one
    {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    {ι₀ : Type*} {K₀ : AbstractSimplicialComplex ι₀} (hK₀ : IsTriangulationOf M K₀) :
    Filter.limsup
      (fun T : ManifoldTriangulation M ↦ (cyclicChromaticNumber T.2.1 : ℝ) / (T.1 : ℝ))
      (Filter.comap (fun T : ManifoldTriangulation M ↦ T.1) Filter.atTop) = 1 := by
  obtain ⟨_, ⟨e₀⟩⟩ := isTriangulationOf_iff.mp hK₀
  exact limsup_cyclicChromaticNumber_div_eq_one_aux
    (fun hT ↦ isClosedSurfaceTriangulation_of_homeomorph_chartedSpace
      (isTriangulationOf_iff.mp hT).2.some)
    hK₀ (isClosedSurfaceTriangulation_of_homeomorph_chartedSpace e₀)

/-- **Exact asymptotic equality for the Klein bottle (Section 5, Eq. (31))**:
unconditionally, over all finite simplicial triangulations `T` of `KleinBottleQuotient`
(witnessed by `kleinBottle8`), $\limsup_{|V(T)| \to \infty} \xi(T) / |V(T)| = 1$. -/
theorem limsup_cyclicChromaticNumber_div_kleinBottle_eq_one :
    Filter.limsup
      (fun T : ManifoldTriangulation KleinBottleQuotient ↦
        (cyclicChromaticNumber T.2.1 : ℝ) / (T.1 : ℝ))
      (Filter.comap (fun T : ManifoldTriangulation KleinBottleQuotient ↦ T.1) Filter.atTop) = 1 :=
  limsup_cyclicChromaticNumber_div_eq_one
    (isTriangulationOf_iff.mpr
      (isKleinBottleTriangulation_iff.mp isKleinBottleTriangulation_kleinBottle8))

end AsymptoticRatio

end Papers.arxiv_2608_06863
