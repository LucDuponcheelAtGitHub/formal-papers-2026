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

public import Papers.arxiv_2608_06863.KleinBottleBridge

import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.Models
import Papers.arxiv_2608_06863.KleinBottleRealization

/-!
# Disproof of the First Chen–Lawrencenko Conjecture on the Klein Bottle

Formalization of Section 4 (Theorem 2) of
John M. Campbell, *On two conjectures on triangulations of 2-manifolds* (`arXiv:2608.06863`,
`TriangulationsV274.tex` lines 386–523).

## Main declarations

- `Papers.arxiv_2608_06863.faceCount_one_eq_three_mul_natCard_of_eulerChar_zero`
  (Eq. (24)): $|E(S)| = 3 |V(S)|$ for any closed surface triangulation $S$ with $\chi(S) = 0$.
- `Papers.arxiv_2608_06863.seven_le_natCard_of_isClosedSurfaceTriangulation_eulerChar_zero`
  (Eq. (26)): $|V(S)| \geq 7$ when $\chi(S) = 0$.
- `Papers.arxiv_2608_06863.isCombinatoriallyOrientable_of_isClosedSurfaceTriangulation_seven`:
  every 7-vertex closed surface triangulation with $\chi = 0$ is combinatorially orientable.
- `Papers.arxiv_2608_06863.combinatorialKleinBottleMinVertices_eq_eight`,
  `Papers.arxiv_2608_06863.kleinBottleMinVertices_eq_eight`: $V_{\min}(K) = 8$ for both
  combinatorial and topological Klein bottle triangulations.
- `Papers.arxiv_2608_06863.kleinBottle8Coloring`,
  `Papers.arxiv_2608_06863.isCyclicColoration_kleinBottle8Coloring`,
  `Papers.arxiv_2608_06863.cyclicChromaticNumber_kleinBottle8_le_nine` (Eq. (27)).
- `Papers.arxiv_2608_06863.card_fiber_le_two_of_isCyclicColoration_kleinBottle8`
  (Eq. (29)), `Papers.arxiv_2608_06863.nine_le_cyclicChromaticNumber_kleinBottle8`
  (Eq. (30)), `Papers.arxiv_2608_06863.cyclicChromaticNumber_kleinBottle8_eq_nine`.
- `Papers.arxiv_2608_06863.exists_minimal_kleinBottleTriangulation_counterexample`
  (Theorem 2): there exists a vertex-minimal triangulation $T$ of the
  Klein bottle with $|T| \cong [0, 1]^2 / {\sim}$, $|V(T)| = V_{\min}(K) = 8$, and $\xi(T) = 9$.

## Source correspondence

- Section 4 (`TriangulationsV274.tex` lines 386–523): all declarations in this module.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_06863

open AbstractSimplicialComplex PreAbstractSimplicialComplex

/-! ### 1. Edge-vertex relation and 7-vertex Klein bottle impossibility -/

section MinimalVertexBound

variable {ι κ : Type*}

/-- For any closed surface triangulation $S$ with Euler characteristic $\chi(S) = 0$, the edge
and vertex counts satisfy $|E(S)| = 3 |V(S)|$ (Eq. (23), Eq. (24)). -/
theorem faceCount_one_eq_three_mul_natCard_of_eulerChar_zero
    {K : AbstractSimplicialComplex ι}
    (hclosed : K.IsClosedSurfaceTriangulation) (hchi : K.eulerChar = 0) :
    K.faceCount 1 = 3 * Nat.card ι := by
  have hf1 := hclosed.faceCount_one_eq
  rw [K.faceCount_zero_eq_natCard, hchi] at hf1
  omega

/-- Every closed surface triangulation $S$ with $\chi(S) = 0$ has at least $7$ vertices
(Eq. (25), Eq. (26)). -/
theorem seven_le_natCard_of_isClosedSurfaceTriangulation_eulerChar_zero
    {K : AbstractSimplicialComplex ι}
    (hclosed : K.IsClosedSurfaceTriangulation) (hchi : K.eulerChar = 0) :
    7 ≤ Nat.card ι := by
  have h6 : 6 ≤ Nat.card ι := hclosed.six_le_natCard_of_eulerChar_le_one (by omega)
  have hE : K.faceCount 1 = 3 * Nat.card ι :=
    faceCount_one_eq_three_mul_natCard_of_eulerChar_zero hclosed hchi
  have : Finite ι := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsub : {σ : Finset ι | σ ∈ K ∧ σ.card = 2} ⊆ {σ : Finset ι | σ.card = 2} :=
    fun _ h ↦ h.2
  have hle_choose : K.faceCount 1 ≤ (Nat.card ι).choose 2 := by
    rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
    calc
      Set.ncard {σ : Finset ι | σ ∈ K ∧ σ.card = 2} ≤
          Set.ncard {σ : Finset ι | σ.card = 2} := Set.ncard_le_ncard hsub
      _ = ((Finset.univ.powersetCard 2 : Finset (Finset ι)) : Set (Finset ι)).ncard := by
          congr 1
          ext σ
          simp
      _ = (Finset.univ.powersetCard 2 : Finset (Finset ι)).card := Set.ncard_coe_finset _
      _ = (Fintype.card ι).choose 2 := Finset.card_powersetCard 2 Finset.univ
      _ = (Nat.card ι).choose 2 := by rw [Nat.card_eq_fintype_card]
  have hne6 : Nat.card ι ≠ 6 := by
    intro h6'
    rw [hE, h6'] at hle_choose
    exact absurd hle_choose (by decide)
  omega

private def mapComplex (e : ι ≃ κ) (K : AbstractSimplicialComplex ι) :
    AbstractSimplicialComplex κ where
  faces := {τ : Finset κ | τ.map e.symm.toEmbedding ∈ K}
  isRelLowerSet_faces := by
    intro a ha
    change Finset.map e.symm.toEmbedding a ∈ K at ha
    refine ⟨Finset.map_nonempty.mp (K.isRelLowerSet_faces ha).1, fun {b} hba hb ↦ ?_⟩
    change Finset.map e.symm.toEmbedding b ∈ K
    exact (K.isRelLowerSet_faces ha).2 (Finset.map_subset_map.mpr hba) (Finset.map_nonempty.mpr hb)
  singleton_mem := fun v ↦ by
    change Finset.map e.symm.toEmbedding ({v} : Finset κ) ∈ K.faces
    simpa using K.singleton_mem (e.symm v)

private def mapComplexEquiv (e : ι ≃ κ) (K : AbstractSimplicialComplex ι) :
    K.toPreAbstractSimplicialComplex.SimplicialEquiv
      (mapComplex e K).toPreAbstractSimplicialComplex where
  toEquiv := e
  map_mem_iff' σ := by
    change (σ.map e.toEmbedding).map e.symm.toEmbedding ∈ K ↔ σ ∈ K
    have hid : (σ.map e.toEmbedding).map e.symm.toEmbedding = σ := by
      ext x
      simp
    rw [hid]

private def tri20 : List (Fin 7 × Fin 7 × Fin 7) :=
  [(1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 2, 6), (1, 3, 4),
   (1, 3, 5), (1, 3, 6), (1, 4, 5), (1, 4, 6), (1, 5, 6),
   (2, 3, 4), (2, 3, 5), (2, 3, 6), (2, 4, 5), (2, 4, 6),
   (2, 5, 6), (3, 4, 5), (3, 4, 6), (3, 5, 6), (4, 5, 6)]

private def triFin7 (t : Fin 7 × Fin 7 × Fin 7) : Finset (Fin 7) :=
  {t.1, t.2.1, t.2.2}

private def pairs15 : List (Fin 7 × Fin 7) :=
  [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
   (2, 3), (2, 4), (2, 5), (2, 6),
   (3, 4), (3, 5), (3, 6),
   (4, 5), (4, 6), (5, 6)]

private def pairTarget (p : Fin 7 × Fin 7) : ℕ :=
  if p == (1, 3) || p == (2, 3) || p == (2, 6) || p == (4, 6) || p == (4, 5) || p == (1, 5) then
    1
  else
    2

private def triHasPair (t : Fin 7 × Fin 7 × Fin 7) (p : Fin 7 × Fin 7) : Bool :=
  (p.1 == t.1 || p.1 == t.2.1 || p.1 == t.2.2) &&
  (p.2 == t.1 || p.2 == t.2.1 || p.2 == t.2.2)

private def maskEdgeCount (m : ℕ) (p : Fin 7 × Fin 7) : ℕ :=
  ((List.range 20).filter fun i ↦ m.testBit i && triHasPair (tri20.getD i (0, 0, 0)) p).length

private def remEdgeCount (idx : ℕ) (p : Fin 7 × Fin 7) : ℕ :=
  ((List.range (20 - idx)).filter fun d ↦ triHasPair (tri20.getD (idx + d) (0, 0, 0)) p).length

private def validMasksAux : ℕ → ℕ → ℕ → List ℕ
  | 0, _, m =>
      if pairs15.all fun p ↦ decide (maskEdgeCount m p == pairTarget p) then [m] else []
  | rem + 1, idx, m =>
      let ok := pairs15.all fun p ↦
        let c := maskEdgeCount m p
        let tgt := pairTarget p
        decide (c ≤ tgt) && decide (tgt ≤ c + remEdgeCount idx p)
      if ok then
        validMasksAux rem (idx + 1) m ++ validMasksAux rem (idx + 1) (m ||| (1 <<< idx))
      else
        []

private def validMasks : List ℕ :=
  validMasksAux 20 0 0

private lemma validMasks_eq : validMasks = [403994, 361798] := by
  decide

private lemma mem_validMasks_of_exact (m : ℕ) (hm : m < 2 ^ 20)
    (hp : ∀ p ∈ pairs15, maskEdgeCount m p = pairTarget p) :
    m ∈ validMasks := by
  have hfilter_mono : ∀ (l : List ℕ) (p q : ℕ → Bool),
      (∀ x, p x = true → q x = true) → (l.filter p).length ≤ (l.filter q).length := by
    intro l p q hpq
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons]
      cases hpx : p x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases q x <;> simp [ih, Nat.le_succ_of_le ih]
      · simp only [↓reduceIte, hpq x hpx, List.length_cons]
        exact Nat.succ_le_succ ih
  have hfilter_part : ∀ (l : List ℕ) (p : ℕ → Bool),
      l.length = (l.filter p).length + (l.filter fun x ↦ !p x).length := by
    intro l p
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.length_cons, List.filter_cons]
      cases p x <;> simp <;> omega
  have hstep : ∀ (rem idx : ℕ), idx + rem = 20 →
      m ∈ validMasksAux rem idx (m &&& ((1 <<< idx) - 1)) := by
    intro rem
    induction rem with
    | zero =>
      intro idx hidx
      have hi20 : idx = 20 := by omega
      subst hi20
      have hall : m &&& ((1 <<< 20) - 1) = m := by
        rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_eq_of_lt hm
      rw [hall]
      dsimp only [validMasksAux]
      have hok : (pairs15.all fun p ↦ decide (maskEdgeCount m p == pairTarget p)) = true := by
        rw [List.all_eq_true]
        intro p hpm
        rw [hp p hpm]
        simp
      rw [hok]
      simp
    | succ rem ih =>
      intro k hk
      set m0 := m &&& ((1 <<< k) - 1)
      set m1 := m &&& ((1 <<< (k + 1)) - 1)
      have ihk : m ∈ validMasksAux rem (k + 1) m1 := ih (k + 1) (by omega)
      have hsplit : m1 = m0 ∨ m1 = m0 ||| (1 <<< k) := by
        by_cases hb : m.testBit k
        · right
          apply Nat.eq_of_testBit_eq
          intro j
          simp only [m0, m1, Nat.one_shiftLeft, Nat.testBit_and, Nat.testBit_or,
            Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
          by_cases hjk : j = k
          · subst hjk
            simp [hb]
          · by_cases hjlt : j < k
            · have hjlt1 : j < k + 1 := Nat.lt_succ_of_lt hjlt
              simp [hjlt, hjlt1, Ne.symm hjk]
            · have hnot1 : ¬ j < k + 1 := by omega
              simp [hjlt, hnot1, Ne.symm hjk]
        · left
          apply Nat.eq_of_testBit_eq
          intro j
          simp only [m0, m1, Nat.one_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
          by_cases hjk : j = k
          · subst hjk
            simp [hb]
          · by_cases hjlt : j < k
            · have hjlt1 : j < k + 1 := Nat.lt_succ_of_lt hjlt
              simp [hjlt, hjlt1]
            · have hnot1 : ¬ j < k + 1 := by omega
              simp [hjlt, hnot1]
      have hok : (pairs15.all fun p ↦
          let c := maskEdgeCount m0 p
          let tgt := pairTarget p
          decide (c ≤ tgt) && decide (tgt ≤ c + remEdgeCount k p)) = true := by
        rw [List.all_eq_true]
        intro p hpm
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, ← hp p hpm]
        have hm0_le : maskEdgeCount m0 p ≤ maskEdgeCount m p := by
          refine hfilter_mono (List.range 20) _ _ fun i hi ↦ ?_
          simp only [m0, Nat.testBit_and, Bool.and_eq_true] at hi ⊢
          exact ⟨hi.1.1, hi.2⟩
        refine ⟨hm0_le, ?_⟩
        let L_all := (List.range 20).filter fun i ↦
          m.testBit i && triHasPair (tri20.getD i (0, 0, 0)) p
        have hpart := hfilter_part L_all (fun i ↦ decide (i < k))
        have hlt_le : (L_all.filter fun i ↦ decide (i < k)).length ≤ maskEdgeCount m0 p := by
          dsimp only [L_all, maskEdgeCount]
          rw [List.filter_filter]
          refine hfilter_mono (List.range 20) _ _ fun i hi ↦ ?_
          simp only [m0, Nat.one_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
            Bool.and_eq_true, decide_eq_true_eq] at hi ⊢
          exact ⟨⟨hi.2.1, hi.1⟩, hi.2.2⟩
        have hge_le : (L_all.filter fun i ↦ !decide (i < k)).length ≤ remEdgeCount k p := by
          have hmap : (L_all.filter fun i ↦ !decide (i < k)).map (fun i ↦ i - k) =
              ((List.range (20 - k)).filter fun d ↦
                m.testBit (k + d) && triHasPair (tri20.getD (k + d) (0, 0, 0)) p) := by
            simp only [L_all, List.filter_filter]
            have hrange : List.range 20 = List.range k ++ (List.range (20 - k)).map (k + ·) := by
              have h20 : 20 = k + (20 - k) := by omega
              conv_lhs => rw [h20, List.range_add]
            rw [hrange, List.filter_append, List.map_append]
            have h1 : ((List.range k).filter fun x ↦
                !decide (x < k) && (m.testBit x && triHasPair (tri20.getD x (0, 0, 0)) p)) =
                [] := by
              rw [List.filter_eq_nil_iff]
              intro x hx
              simp [List.mem_range.mp hx]
            rw [h1, List.map_nil, List.nil_append, List.filter_map, List.map_map]
            have hcomp : ((fun i ↦ i - k) ∘ (k + ·)) = id := by
              funext d; simp
            rw [hcomp, List.map_id]
            congr 1
            ext d
            simp
          rw [← List.length_map (f := fun i ↦ i - k), hmap]
          refine hfilter_mono (List.range (20 - k)) _ _ fun d hd ↦ ?_
          simp only [Bool.and_eq_true] at hd
          exact hd.2
        change L_all.length ≤ maskEdgeCount m0 p + remEdgeCount k p
        omega
      dsimp only [validMasksAux]
      rw [hok]
      simp only [↓reduceIte, List.mem_append]
      rcases hsplit with h0 | h1
      · exact Or.inl (h0 ▸ ihk)
      · exact Or.inr (h1 ▸ ihk)
  have h0 : m &&& ((1 <<< 0) - 1) = 0 := by
    rw [Nat.shiftLeft_zero, Nat.sub_self, Nat.and_zero]
  have h := hstep 20 0 rfl
  rw [h0] at h
  exact h

private def maskToFaces (m : ℕ) : Finset (Finset (Fin 7)) :=
  {{0, 1, 3}, {0, 1, 5}, {0, 2, 3}, {0, 2, 6}, {0, 4, 5}, {0, 4, 6}} ∪
    (((List.range 20).filter fun i ↦ m.testBit i).map
      fun i ↦ triFin7 (tri20.getD i (0, 0, 0))).toFinset

private lemma maskToFaces_403994 :
    maskToFaces 403994 =
      {{0, 1, 3}, {0, 1, 5}, {0, 2, 3}, {0, 2, 6}, {0, 4, 5}, {0, 4, 6}, {1, 2, 4},
       {1, 2, 6}, {1, 3, 4}, {1, 5, 6}, {2, 3, 5}, {2, 4, 5}, {3, 4, 6}, {3, 5, 6}} := by
  decide

private def refl7 : Fin 7 ≃ Fin 7 where
  toFun := ![0, 1, 4, 5, 2, 3, 6]
  invFun := ![0, 1, 4, 5, 2, 3, 6]
  left_inv x := by fin_cases x <;> decide
  right_inv x := by fin_cases x <;> decide

private lemma maskToFaces_361798 :
    maskToFaces 361798 =
      (maskToFaces 403994).image (fun σ ↦ σ.map refl7.toEmbedding) := by
  decide

private lemma pure_two_eq_ofTriangles {K : AbstractSimplicialComplex (Fin 7)}
    (hclosed : K.IsClosedSurfaceTriangulation)
    (F : Finset (Finset (Fin 7))) (hcover : ∀ v : Fin 7, ∃ t ∈ F, v ∈ t)
    (hcard3 : ∀ t ∈ F, t.card = 3)
    (hfaces2 : ∀ σ : Finset (Fin 7), σ.card = 3 → (σ ∈ K ↔ σ ∈ F)) :
    K = ofTriangles F hcover := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_ofTriangles_iff]
  refine ⟨fun hσ ↦ ⟨(K.isRelLowerSet_faces hσ).1, ?_⟩, fun ⟨hσ, t, ht, hsub⟩ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
    have hlk : (K.vertexLink v).IsLinkCycle :=
      isInteriorVertex_iff.mp (hclosed.isInteriorVertex v)
    have hpure1 : (K.vertexLink v).IsPure 1 :=
      (PreAbstractSimplicialComplex.isLinkCycle_iff.mp hlk).2.1
    rw [PreAbstractSimplicialComplex.isPure_iff] at hpure1
    by_cases hne_er : (σ.erase v).Nonempty
    · have herase_mem : σ.erase v ∈ K.vertexLink v := by
        rw [mem_vertexLink_iff]
        refine ⟨hne_er, Finset.notMem_erase v σ, ?_⟩
        rwa [Finset.insert_erase hv]
      obtain ⟨ρ, hρ_mem, hsub_ρ, hρ_card⟩ := hpure1 (σ.erase v) herase_mem
      rw [mem_vertexLink_iff] at hρ_mem
      refine ⟨insert v ρ, (hfaces2 (insert v ρ) ?_).mp hρ_mem.2.2, ?_⟩
      · rw [Finset.card_insert_of_notMem hρ_mem.2.1, hρ_card]
      · intro x hx
        by_cases hxv : x = v
        · subst hxv; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hsub_ρ (Finset.mem_erase.mpr ⟨hxv, hx⟩))
    · rw [Finset.not_nonempty_iff_eq_empty] at hne_er
      obtain ⟨t, htF, hvt⟩ := hcover v
      refine ⟨t, htF, ?_⟩
      intro x hx
      have hxv : x = v := by
        by_contra hne
        have : x ∈ σ.erase v := Finset.mem_erase.mpr ⟨hne, hx⟩
        rw [hne_er] at this
        exact Finset.notMem_empty x this
      rwa [hxv]
  · exact (K.isRelLowerSet_faces ((hfaces2 t (hcard3 t ht)).mpr ht)).2 hsub hσ

private lemma exists_six_cycle_fin7 (G : SimpleGraph (Fin 7))
    (hvert : ∀ v : Fin 7, v ≠ 0 → {w : Fin 7 | G.Adj v w}.ncard = 2)
    (hzero : ∀ u w : Fin 7, G.Adj u w → u ≠ 0 ∧ w ≠ 0)
    (hconn : ∀ u w : Fin 7, u ≠ 0 → w ≠ 0 → G.Reachable u w) :
    ∃ v₁ v₂ v₃ v₄ v₅ : Fin 7,
      [0, 1, v₁, v₂, v₃, v₄, v₅].Nodup ∧
      G.Adj 1 v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₃ v₄ ∧ G.Adj v₄ v₅ ∧ G.Adj v₅ 1 := by
  have hex_other : ∀ (u : Fin 7), u ≠ 0 → ∀ x, G.Adj u x → ∃ y, G.Adj u y ∧ y ≠ x := by
    intro u hu x hx
    by_contra hnot
    push Not at hnot
    have heq : {w : Fin 7 | G.Adj u w} = {x} :=
      Set.ext fun w ↦ ⟨fun hw ↦ Set.mem_singleton_iff.mpr (hnot w hw),
        fun hw ↦ Set.mem_singleton_iff.mp hw ▸ hx⟩
    have hc := hvert u hu
    rw [heq, Set.ncard_singleton] at hc
    omega
  have htwo_eq : ∀ (u a b c : Fin 7), u ≠ 0 → a ≠ b → G.Adj u a → G.Adj u b → G.Adj u c →
      c = a ∨ c = b := by
    intro u a b c hu hab ha hb hc
    have hfin : ({w : Fin 7 | G.Adj u w} : Set (Fin 7)).Finite := Set.toFinite _
    have hsub : ({a, b} : Finset (Fin 7)) ⊆ hfin.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [hfin.mem_toFinset]
      rcases hx with rfl | rfl <;> assumption
    have hcard_eq : ({a, b} : Finset (Fin 7)).card = hfin.toFinset.card := by
      rw [Finset.card_pair hab, ← Set.ncard_coe_finset, hfin.coe_toFinset, hvert u hu]
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hcm : c ∈ ({a, b} : Finset (Fin 7)) := by
      rw [heq, hfin.mem_toFinset]
      exact hc
    simpa using hcm
  have hno_short : ∀ (S : Finset (Fin 7)), (0 : Fin 7) ∉ S → S.card < 6 → S.Nonempty →
      (∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S) → False := by
    intro S hS0 hcard hne hclosedS
    have hsub : S ⊆ Finset.univ.erase (0 : Fin 7) := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h0 ↦ hS0 (h0 ▸ hx), Finset.mem_univ x⟩
    have herase_card : (Finset.univ.erase (0 : Fin 7)).card = 6 := by decide
    have hdiff_pos : 0 < (Finset.univ.erase (0 : Fin 7) \ S).card := by
      rw [Finset.card_sdiff_of_subset hsub, herase_card]
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hdiff_pos
    obtain ⟨hz_er, hzS⟩ := Finset.mem_sdiff.mp hz
    have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz_er).1
    obtain ⟨u₀, hu₀S⟩ := hne
    have hu₀0 : u₀ ≠ 0 := fun h0 ↦ hS0 (h0 ▸ hu₀S)
    obtain ⟨p⟩ := hconn u₀ z hu₀0 hz0
    have hwalk : ∀ {x y} (w : G.Walk x y), x ∈ S → y ∈ S := by
      intro x y w
      induction w with
      | nil => exact fun hx ↦ hx
      | @cons a b c hab _ ih => exact fun ha ↦ ih (hclosedS a ha b hab)
    exact hzS (hwalk p hu₀S)
  have h10 : (1 : Fin 7) ≠ 0 := by decide
  obtain ⟨v₁, hadj01⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hvert 1 h10]; omega)
  change G.Adj 1 v₁ at hadj01
  have hv₁0 : v₁ ≠ 0 := (hzero 1 v₁ hadj01).2
  have hv₁1 : v₁ ≠ 1 := (G.ne_of_adj hadj01).symm
  obtain ⟨v₂, hadj12, hv₂1⟩ := hex_other v₁ hv₁0 1 hadj01.symm
  have hv₂0 : v₂ ≠ 0 := (hzero v₁ v₂ hadj12).2
  have hv₂v₁ : v₂ ≠ v₁ := (G.ne_of_adj hadj12).symm
  obtain ⟨v₃, hadj23, hv₃v₁⟩ := hex_other v₂ hv₂0 v₁ hadj12.symm
  have hv₃0 : v₃ ≠ 0 := (hzero v₂ v₃ hadj23).2
  have hv₃v₂ : v₃ ≠ v₂ := (G.ne_of_adj hadj23).symm
  have hv₃1 : v₃ ≠ 1 := by
    intro h
    subst h
    refine hno_short {1, v₁, v₂} (by simp [h10.symm, hv₁0.symm, hv₂0.symm]) ?_ ⟨1, by simp⟩ ?_
    · rw [Finset.card_insert_of_notMem (by simp [hv₁1.symm, hv₂1.symm]),
        Finset.card_insert_of_notMem (by simp [hv₂v₁.symm]), Finset.card_singleton]
      omega
    · intro u hu w huw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with hu0 | hu1 | hu2
      · subst hu0
        rcases htwo_eq 1 v₁ v₂ w h10 hv₂v₁.symm hadj01 hadj23.symm huw with rfl | rfl <;> simp
      · rw [hu1] at huw
        rcases htwo_eq v₁ 1 v₂ w hv₁0 hv₂1.symm hadj01.symm hadj12 huw with rfl | rfl <;> simp
      · rw [hu2] at huw
        rcases htwo_eq v₂ v₁ 1 w hv₂0 hv₁1 hadj12.symm hadj23 huw with rfl | rfl <;> simp
  obtain ⟨v₄, hadj34, hv₄v₂⟩ := hex_other v₃ hv₃0 v₂ hadj23.symm
  have hv₄0 : v₄ ≠ 0 := (hzero v₃ v₄ hadj34).2
  have hv₄v₃ : v₄ ≠ v₃ := (G.ne_of_adj hadj34).symm
  have hv₄1 : v₄ ≠ 1 := by
    intro h
    subst h
    refine hno_short {1, v₁, v₂, v₃} (by simp [h10.symm, hv₁0.symm, hv₂0.symm, hv₃0.symm]) ?_
      ⟨1, by simp⟩ ?_
    · rw [Finset.card_insert_of_notMem (by simp [hv₁1.symm, hv₂1.symm, hv₃1.symm]),
        Finset.card_insert_of_notMem (by simp [hv₂v₁.symm, hv₃v₁.symm]),
        Finset.card_insert_of_notMem (by simp [hv₃v₂.symm]), Finset.card_singleton]
      omega
    · intro u hu w huw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with hu0 | hu1 | hu2 | hu3
      · subst hu0
        rcases htwo_eq 1 v₁ v₃ w h10 hv₃v₁.symm hadj01 hadj34.symm huw with rfl | rfl <;> simp
      · rw [hu1] at huw
        rcases htwo_eq v₁ 1 v₂ w hv₁0 hv₂1.symm hadj01.symm hadj12 huw with rfl | rfl <;> simp
      · rw [hu2] at huw
        rcases htwo_eq v₂ v₁ v₃ w hv₂0 hv₃v₁.symm hadj12.symm hadj23 huw with rfl | rfl <;> simp
      · rw [hu3] at huw
        rcases htwo_eq v₃ v₂ 1 w hv₃0 hv₂1 hadj23.symm hadj34 huw with rfl | rfl <;> simp
  have hv₄v₁ : v₄ ≠ v₁ := by
    intro h
    rw [h] at hadj34
    rcases htwo_eq v₁ 1 v₂ v₃ hv₁0 hv₂1.symm hadj01.symm hadj12 hadj34.symm with h1 | h2
    · exact hv₃1 h1
    · exact hv₃v₂ h2
  obtain ⟨v₅, hadj45, hv₅v₃⟩ := hex_other v₄ hv₄0 v₃ hadj34.symm
  have hv₅0 : v₅ ≠ 0 := (hzero v₄ v₅ hadj45).2
  have hv₅v₄ : v₅ ≠ v₄ := (G.ne_of_adj hadj45).symm
  have hv₅1 : v₅ ≠ 1 := by
    intro h
    subst h
    refine hno_short {1, v₁, v₂, v₃, v₄}
      (by simp [h10.symm, hv₁0.symm, hv₂0.symm, hv₃0.symm, hv₄0.symm]) ?_ ⟨1, by simp⟩ ?_
    · rw [Finset.card_insert_of_notMem (by simp [hv₁1.symm, hv₂1.symm, hv₃1.symm, hv₄1.symm]),
        Finset.card_insert_of_notMem (by simp [hv₂v₁.symm, hv₃v₁.symm, hv₄v₁.symm]),
        Finset.card_insert_of_notMem (by simp [hv₃v₂.symm, hv₄v₂.symm]),
        Finset.card_insert_of_notMem (by simp [hv₄v₃.symm]), Finset.card_singleton]
      omega
    · intro u hu w huw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with hu0 | hu1 | hu2 | hu3 | hu4
      · subst hu0
        rcases htwo_eq 1 v₁ v₄ w h10 hv₄v₁.symm hadj01 hadj45.symm huw with rfl | rfl <;> simp
      · rw [hu1] at huw
        rcases htwo_eq v₁ 1 v₂ w hv₁0 hv₂1.symm hadj01.symm hadj12 huw with rfl | rfl <;> simp
      · rw [hu2] at huw
        rcases htwo_eq v₂ v₁ v₃ w hv₂0 hv₃v₁.symm hadj12.symm hadj23 huw with rfl | rfl <;> simp
      · rw [hu3] at huw
        rcases htwo_eq v₃ v₂ v₄ w hv₃0 hv₄v₂.symm hadj23.symm hadj34 huw with rfl | rfl <;> simp
      · rw [hu4] at huw
        rcases htwo_eq v₄ v₃ 1 w hv₄0 hv₃1 hadj34.symm hadj45 huw with rfl | rfl <;> simp
  have hv₅v₁ : v₅ ≠ v₁ := by
    intro h
    rw [h] at hadj45
    rcases htwo_eq v₁ 1 v₂ v₄ hv₁0 hv₂1.symm hadj01.symm hadj12 hadj45.symm with h1 | h2
    · exact hv₄1 h1
    · exact hv₄v₂ h2
  have hv₅v₂ : v₅ ≠ v₂ := by
    intro h
    rw [h] at hadj45
    rcases htwo_eq v₂ v₁ v₃ v₄ hv₂0 hv₃v₁.symm hadj12.symm hadj23 hadj45.symm with h1 | h2
    · exact hv₄v₁ h1
    · exact hv₄v₃ h2
  obtain ⟨w, hadj5w, hwv₄⟩ := hex_other v₅ hv₅0 v₄ hadj45.symm
  have hw0 : w ≠ 0 := (hzero v₅ w hadj5w).2
  have hwv₅ : w ≠ v₅ := (G.ne_of_adj hadj5w).symm
  have hwv₁ : w ≠ v₁ := fun h ↦ by
    rw [h] at hadj5w
    rcases htwo_eq v₁ 1 v₂ v₅ hv₁0 hv₂1.symm hadj01.symm hadj12 hadj5w.symm with h1 | h2
    · exact hv₅1 h1
    · exact hv₅v₂ h2
  have hwv₂ : w ≠ v₂ := fun h ↦ by
    rw [h] at hadj5w
    rcases htwo_eq v₂ v₁ v₃ v₅ hv₂0 hv₃v₁.symm hadj12.symm hadj23 hadj5w.symm with h1 | h2
    · exact hv₅v₁ h1
    · exact hv₅v₃ h2
  have hwv₃ : w ≠ v₃ := fun h ↦ by
    rw [h] at hadj5w
    rcases htwo_eq v₃ v₂ v₄ v₅ hv₃0 hv₄v₂.symm hadj23.symm hadj34 hadj5w.symm with h1 | h2
    · exact hv₅v₂ h1
    · exact hv₅v₄ h2
  have hw1 : w = 1 := by
    have hall7 : ({0, 1, v₁, v₂, v₃, v₄, v₅} : Finset (Fin 7)) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_insert_of_notMem (by simp [h10.symm, hv₁0.symm, hv₂0.symm, hv₃0.symm,
          hv₄0.symm, hv₅0.symm]),
        Finset.card_insert_of_notMem (by simp [hv₁1.symm, hv₂1.symm, hv₃1.symm, hv₄1.symm,
          hv₅1.symm]),
        Finset.card_insert_of_notMem (by simp [hv₂v₁.symm, hv₃v₁.symm, hv₄v₁.symm, hv₅v₁.symm]),
        Finset.card_insert_of_notMem (by simp [hv₃v₂.symm, hv₄v₂.symm, hv₅v₂.symm]),
        Finset.card_insert_of_notMem (by simp [hv₄v₃.symm, hv₅v₃.symm]),
        Finset.card_insert_of_notMem (by simp [hv₅v₄.symm]), Finset.card_singleton]
      simp
    have hwm : w ∈ ({0, 1, v₁, v₂, v₃, v₄, v₅} : Finset (Fin 7)) := by
      rw [hall7]
      exact Finset.mem_univ w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwm
    rcases hwm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hw0 rfl).elim
    · rfl
    · exact (hwv₁ rfl).elim
    · exact (hwv₂ rfl).elim
    · exact (hwv₃ rfl).elim
    · exact (hwv₄ rfl).elim
    · exact (hwv₅ rfl).elim
  subst hw1
  refine ⟨v₁, v₂, v₃, v₄, v₅, ?_, hadj01, hadj12, hadj23, hadj34, hadj45, hadj5w⟩
  simp [h10.symm, hv₁0.symm, hv₂0.symm, hv₃0.symm, hv₄0.symm, hv₅0.symm,
    hv₁1.symm, hv₂1.symm, hv₃1.symm, hv₄1.symm, hv₅1.symm,
    hv₂v₁.symm, hv₃v₁.symm, hv₄v₁.symm, hv₅v₁.symm,
    hv₃v₂.symm, hv₄v₂.symm, hv₅v₂.symm,
    hv₄v₃.symm, hv₅v₃.symm, hv₅v₄.symm]

private lemma tri20_zero_notMem (j : Fin 20) :
    (0 : Fin 7) ∉ triFin7 (tri20.getD j.1 (0, 0, 0)) := by
  fin_cases j <;> decide

private lemma tri20_sub16_card3 (j : Fin 20) :
    triFin7 (tri20.getD j.1 (0, 0, 0)) ⊆ ({1, 2, 3, 4, 5, 6} : Finset (Fin 7)) ∧
      (triFin7 (tri20.getD j.1 (0, 0, 0))).card = 3 := by
  fin_cases j <;> decide

private lemma tri20_inj (a b : Fin 20)
    (hab : triFin7 (tri20.getD a.1 (0, 0, 0)) = triFin7 (tri20.getD b.1 (0, 0, 0))) :
    a = b := by
  have hchk : (List.finRange 20).all (fun x : Fin 20 ↦ (List.finRange 20).all fun y : Fin 20 ↦
      !decide (triFin7 (tri20.getD x.1 (0, 0, 0)) = triFin7 (tri20.getD y.1 (0, 0, 0))) ||
      decide (x = y)) = true := by decide
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk a (List.mem_finRange _))
    b (List.mem_finRange _)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at h1
  exact h1.resolve_left (not_not.mpr hab)

private lemma pairs15_exists_idx {p : Fin 7 × Fin 7} (hp : p ∈ pairs15) :
    ∃ idx : Fin 15, pairs15.getD idx.1 (0, 0) = p := by
  simp only [pairs15, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨8, rfl⟩
  · exact ⟨9, rfl⟩
  · exact ⟨10, rfl⟩
  · exact ⟨11, rfl⟩
  · exact ⟨12, rfl⟩
  · exact ⟨13, rfl⟩
  · exact ⟨14, rfl⟩

private lemma tri20_hasPair_of_sub {j : Fin 20} {p : Fin 7 × Fin 7}
    (hp : p ∈ pairs15)
    (hsub : ({p.1, p.2} : Finset (Fin 7)) ⊆ triFin7 (tri20.getD j.1 (0, 0, 0))) :
    triHasPair (tri20.getD j.1 (0, 0, 0)) p = true := by
  have hchk : (List.finRange 15).all (fun idx : Fin 15 ↦
      (List.finRange 20).all fun k : Fin 20 ↦
        let q := pairs15.getD idx.1 (0, 0)
        !decide (({q.1, q.2} : Finset (Fin 7)) ⊆ triFin7 (tri20.getD k.1 (0, 0, 0))) ||
        triHasPair (tri20.getD k.1 (0, 0, 0)) q) = true := by decide
  obtain ⟨idx, rfl⟩ := pairs15_exists_idx hp
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk idx (List.mem_finRange _))
    j (List.mem_finRange _)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h1
  exact h1.resolve_left (not_not.mpr hsub)

private lemma tri20_props_of_hasPair {j : Fin 20} {p : Fin 7 × Fin 7}
    (hp : p ∈ pairs15)
    (hpair : triHasPair (tri20.getD j.1 (0, 0, 0)) p = true) :
    (0 : Fin 7) ∉ triFin7 (tri20.getD j.1 (0, 0, 0)) ∧
      ({p.1, p.2} : Finset (Fin 7)) ⊆ triFin7 (tri20.getD j.1 (0, 0, 0)) ∧
      (triFin7 (tri20.getD j.1 (0, 0, 0))).card = 3 := by
  have hchk : (List.finRange 15).all (fun idx : Fin 15 ↦
      (List.finRange 20).all fun k : Fin 20 ↦
        let q := pairs15.getD idx.1 (0, 0)
        !triHasPair (tri20.getD k.1 (0, 0, 0)) q ||
        decide ((0 : Fin 7) ∉ triFin7 (tri20.getD k.1 (0, 0, 0)) ∧
          ({q.1, q.2} : Finset (Fin 7)) ⊆ triFin7 (tri20.getD k.1 (0, 0, 0)) ∧
          (triFin7 (tri20.getD k.1 (0, 0, 0))).card = 3)) = true := by decide
  obtain ⟨idx, rfl⟩ := pairs15_exists_idx hp
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk idx (List.mem_finRange _))
    j (List.mem_finRange _)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
  rcases h1 with hfalse | hok
  · exfalso
    change triHasPair (tri20.getD j.1 (0, 0, 0)) (pairs15.getD idx.1 (0, 0)) = false at hfalse
    rw [hpair] at hfalse
    cases hfalse
  · exact hok

private lemma six_tris_props :
    ∀ t ∈ ({{0, 1, 3}, {0, 1, 5}, {0, 2, 3}, {0, 2, 6}, {0, 4, 5}, {0, 4, 6}} :
      Finset (Finset (Fin 7))), t.card = 3 ∧ (0 : Fin 7) ∈ t := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma torus7_cover (v : Fin 7) :
    ∃ t ∈ ({{0, 1, 3}, {0, 1, 5}, {0, 2, 3}, {0, 2, 6}, {0, 4, 5}, {0, 4, 6}, {1, 2, 4},
      {1, 2, 6}, {1, 3, 4}, {1, 5, 6}, {2, 3, 5}, {2, 4, 5}, {3, 4, 6}, {3, 5, 6}} :
      Finset (Finset (Fin 7))), v ∈ t := by
  fin_cases v <;> decide

private lemma torus7_card3 :
    ∀ t ∈ ({{0, 1, 3}, {0, 1, 5}, {0, 2, 3}, {0, 2, 6}, {0, 4, 5}, {0, 4, 6}, {1, 2, 4},
      {1, 2, 6}, {1, 3, 4}, {1, 5, 6}, {2, 3, 5}, {2, 4, 5}, {3, 4, 6}, {3, 5, 6}} :
      Finset (Finset (Fin 7))), t.card = 3 := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> decide

private lemma refl_torus7_cover (v : Fin 7) :
    ∃ t ∈ (({{0, 1, 3}, {0, 1, 5}, {0, 2, 3}, {0, 2, 6}, {0, 4, 5}, {0, 4, 6}, {1, 2, 4},
      {1, 2, 6}, {1, 3, 4}, {1, 5, 6}, {2, 3, 5}, {2, 4, 5}, {3, 4, 6}, {3, 5, 6}} :
      Finset (Finset (Fin 7))).image (fun t ↦ t.map refl7.toEmbedding)), v ∈ t := by
  fin_cases v <;> decide

private lemma refl_torus7_card3 :
    ∀ t ∈ (({{0, 1, 3}, {0, 1, 5}, {0, 2, 3}, {0, 2, 6}, {0, 4, 5}, {0, 4, 6}, {1, 2, 4},
      {1, 2, 6}, {1, 3, 4}, {1, 5, 6}, {2, 3, 5}, {2, 4, 5}, {3, 4, 6}, {3, 5, 6}} :
      Finset (Finset (Fin 7))).image (fun t ↦ t.map refl7.toEmbedding)), t.card = 3 := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
  rw [Finset.card_map]
  exact torus7_card3 s hs

/-- Every closed surface triangulation on $7$ vertices with Euler characteristic $\chi = 0$ is
combinatorially orientable (establishing that no $7$-vertex triangulation of the Klein bottle
exists; cf.\ `TriangulationsV274.tex` lines 475–480). -/
theorem isCombinatoriallyOrientable_of_isClosedSurfaceTriangulation_seven
    {K : AbstractSimplicialComplex ι}
    (hclosed : K.IsClosedSurfaceTriangulation) (hchi : K.eulerChar = 0)
    (hcard : Nat.card ι = 7) :
    K.IsCombinatoriallyOrientable := by
  have : Finite ι := Nat.finite_of_card_ne_zero (by omega)
  let e0 : ι ≃ Fin 7 := Finite.equivFinOfCardEq hcard
  let K₀ : AbstractSimplicialComplex (Fin 7) := mapComplex e0 K
  let eq0 := mapComplexEquiv e0 K
  have hclosed₀ : K₀.IsClosedSurfaceTriangulation :=
    (isClosedSurfaceTriangulation_iff_of_simplicialEquiv eq0).mpr hclosed
  have hchi₀ : K₀.eulerChar = 0 :=
    (eulerChar_eq_of_simplicialEquiv eq0).trans hchi
  have hE₀ : K₀.faceCount 1 = 21 := by
    have := faceCount_one_eq_three_mul_natCard_of_eulerChar_zero hclosed₀ hchi₀
    simpa using this
  have hall_edges₀ : ∀ u w : Fin 7, u ≠ w → ({u, w} : Finset (Fin 7)) ∈ K₀ := by
    have hsub : {σ : Finset (Fin 7) | σ ∈ K₀ ∧ σ.card = 2} ⊆ {σ : Finset (Fin 7) | σ.card = 2} :=
      fun _ h ↦ h.2
    have hcard_rhs : Set.ncard {σ : Finset (Fin 7) | σ.card = 2} = 21 := by
      have hset : ({σ : Finset (Fin 7) | σ.card = 2} : Set (Finset (Fin 7))) =
          ((Finset.univ.powersetCard 2 : Finset (Finset (Fin 7))) : Set (Finset (Fin 7))) := by
        ext σ
        simp
      rw [hset, Set.ncard_coe_finset, Finset.card_powersetCard]
      decide
    have hcard_lhs : Set.ncard {σ : Finset (Fin 7) | σ ∈ K₀ ∧ σ.card = 2} = 21 := by
      simpa [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
        using hE₀
    have heq_set : {σ : Finset (Fin 7) | σ ∈ K₀ ∧ σ.card = 2} =
        {σ : Finset (Fin 7) | σ.card = 2} :=
      Set.eq_of_subset_of_ncard_le hsub (by omega)
    intro u w huw
    have hmem : ({u, w} : Finset (Fin 7)) ∈ {σ : Finset (Fin 7) | σ.card = 2} :=
      Finset.card_pair huw
    rw [← heq_set] at hmem
    exact hmem.1
  have hlk₀ : (K₀.vertexLink 0).IsLinkCycle :=
    isInteriorVertex_iff.mp (hclosed₀.isInteriorVertex 0)
  have hlk₀_verts : ∀ u : Fin 7, u ∈ (K₀.vertexLink 0).vertices ↔ u ≠ 0 := fun u ↦ by
    rw [mem_vertices_vertexLink_iff, AbstractSimplicialComplex.oneSkeleton_adj]
    refine ⟨fun ⟨h0u, _⟩ ↦ h0u.symm, fun hu0 ↦ ⟨hu0.symm, hall_edges₀ 0 u hu0.symm⟩⟩
  obtain ⟨v₁, v₂, v₃, v₄, v₅, hnodup, hadj01, hadj12, hadj23, hadj34, hadj45, hadj51⟩ :=
    exists_six_cycle_fin7 (K₀.vertexLink 0).oneSkeleton
      (fun u hu ↦ (PreAbstractSimplicialComplex.isLinkCycle_iff.mp hlk₀).2.2.2.2 u
        ((hlk₀_verts u).mpr hu))
      (fun u w huw ↦ by
        obtain ⟨_, hu0, hw0, _⟩ := oneSkeleton_vertexLink_adj_iff.mp huw
        exact ⟨hu0.symm, hw0.symm⟩)
      (fun u w hu hw ↦ (PreAbstractSimplicialComplex.isLinkCycle_iff.mp hlk₀).2.2.2.1 u
        ((hlk₀_verts u).mpr hu) w ((hlk₀_verts w).mpr hw))
  let f : Fin 7 → Fin 7 := fun x ↦
    if x = 0 then 0
    else if x = 1 then 1
    else if x = v₁ then 3
    else if x = v₂ then 2
    else if x = v₃ then 6
    else if x = v₄ then 4
    else 5
  have hf_map : f 0 = 0 ∧ f 1 = 1 ∧ f v₁ = 3 ∧ f v₂ = 2 ∧ f v₃ = 6 ∧ f v₄ = 4 ∧ f v₅ = 5 := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
    obtain ⟨⟨h01, h0v1, h0v2, h0v3, h0v4, h0v5⟩,
      ⟨h1v1, h1v2, h1v3, h1v4, h1v5⟩,
      ⟨hv12, hv13, hv14, hv15⟩,
      ⟨hv23, hv24, hv25⟩,
      ⟨hv34, hv35⟩,
      hv45, _⟩ := hnodup
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [f]
    · simp [f, Ne.symm h01]
    · simp [f, Ne.symm h0v1, Ne.symm h1v1]
    · simp [f, Ne.symm h0v2, Ne.symm h1v2, Ne.symm hv12]
    · simp [f, Ne.symm h0v3, Ne.symm h1v3, Ne.symm hv13, Ne.symm hv23]
    · simp [f, Ne.symm h0v4, Ne.symm h1v4, Ne.symm hv14, Ne.symm hv24, Ne.symm hv34]
    · simp [f, Ne.symm h0v5, Ne.symm h1v5, Ne.symm hv15, Ne.symm hv25, Ne.symm hv35, Ne.symm hv45]
  have hf_surj : Function.Surjective f := by
    intro y
    have hy : y ∈ ([0, 1, 3, 2, 6, 4, 5] : List (Fin 7)) := by fin_cases y <;> decide
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, hf_map.1⟩
    · exact ⟨1, hf_map.2.1⟩
    · exact ⟨v₁, hf_map.2.2.1⟩
    · exact ⟨v₂, hf_map.2.2.2.1⟩
    · exact ⟨v₃, hf_map.2.2.2.2.1⟩
    · exact ⟨v₄, hf_map.2.2.2.2.2.1⟩
    · exact ⟨v₅, hf_map.2.2.2.2.2.2⟩
  let σ : Fin 7 ≃ Fin 7 :=
    Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hf_surj, hf_surj⟩
  have hσ_map : σ 0 = 0 ∧ σ 1 = 1 ∧ σ v₁ = 3 ∧ σ v₂ = 2 ∧ σ v₃ = 6 ∧ σ v₄ = 4 ∧ σ v₅ = 5 :=
    ⟨hf_map.1, hf_map.2.1, hf_map.2.2.1, hf_map.2.2.2.1, hf_map.2.2.2.2.1,
      hf_map.2.2.2.2.2.1, hf_map.2.2.2.2.2.2⟩
  let K₁ : AbstractSimplicialComplex (Fin 7) := mapComplex σ K₀
  let eq1 := mapComplexEquiv σ K₀
  have hclosed₁ : K₁.IsClosedSurfaceTriangulation :=
    (isClosedSurfaceTriangulation_iff_of_simplicialEquiv eq1).mpr hclosed₀
  have hchi₁ : K₁.eulerChar = 0 :=
    (eulerChar_eq_of_simplicialEquiv eq1).trans hchi₀
  have hF₁ : K₁.faceCount 2 = 14 := by
    have h23 := hclosed₁.two_mul_faceCount_one_eq_three_mul_faceCount_two
    have hE₁ := faceCount_one_eq_three_mul_natCard_of_eulerChar_zero hclosed₁ hchi₁
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hE₁
    omega
  have hzero_tris :
      ({0, 1, 3} : Finset (Fin 7)) ∈ K₁ ∧ ({0, 2, 3} : Finset (Fin 7)) ∈ K₁ ∧
      ({0, 2, 6} : Finset (Fin 7)) ∈ K₁ ∧ ({0, 4, 6} : Finset (Fin 7)) ∈ K₁ ∧
      ({0, 4, 5} : Finset (Fin 7)) ∈ K₁ ∧ ({0, 1, 5} : Finset (Fin 7)) ∈ K₁ := by
    have hmap_tri : ∀ a b : Fin 7, (K₀.vertexLink 0).oneSkeleton.Adj a b →
        ({0, σ a, σ b} : Finset (Fin 7)) ∈ K₁ := by
      intro a b hab
      obtain ⟨_, _, _, hmem0⟩ := oneSkeleton_vertexLink_adj_iff.mp hab
      have himg : ({0, a, b} : Finset (Fin 7)).image σ = {0, σ a, σ b} := by
        ext x
        simp [hσ_map.1]
      rw [← himg]
      exact (eq1.image_mem_iff _).mpr hmem0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hσ_map] using hmap_tri 1 v₁ hadj01
    · convert hmap_tri v₁ v₂ hadj12 using 1
      ext x; simp [hσ_map]; tauto
    · simpa [hσ_map] using hmap_tri v₂ v₃ hadj23
    · convert hmap_tri v₃ v₄ hadj34 using 1
      ext x; simp [hσ_map]; tauto
    · simpa [hσ_map] using hmap_tri v₄ v₅ hadj45
    · convert hmap_tri v₅ 1 hadj51 using 1
      ext x; simp [hσ_map]; tauto
  have hzero_only : ∀ a b : Fin 7, ({0, a, b} : Finset (Fin 7)) ∈ K₁ →
      ({0, a, b} : Finset (Fin 7)).card = 3 →
      ({0, a, b} : Finset (Fin 7)) ∈
        ({{0, 1, 3}, {0, 1, 5}, {0, 2, 3}, {0, 2, 6}, {0, 4, 5}, {0, 4, 6}} :
          Finset (Finset (Fin 7))) := by
    intro a b hmem hcard3
    have ha0 : a ≠ 0 := fun h ↦ by
      subst h
      have hle : ({0, 0, b} : Finset (Fin 7)).card ≤ 2 := by
        have heq : ({0, 0, b} : Finset (Fin 7)) = {0, b} := by ext x; simp
        rw [heq]; exact Finset.card_le_two
      omega
    have hb0 : b ≠ 0 := fun h ↦ by
      subst h
      have hle : ({0, a, 0} : Finset (Fin 7)).card ≤ 2 := by
        have heq : ({0, a, 0} : Finset (Fin 7)) = {0, a} := by ext x; simp [or_comm]
        rw [heq]; exact Finset.card_le_two
      omega
    have hab : a ≠ b := fun h ↦ by
      subst h
      have hle : ({0, a, a} : Finset (Fin 7)).card ≤ 2 := by
        have heq : ({0, a, a} : Finset (Fin 7)) = {0, a} := by ext x; simp
        rw [heq]; exact Finset.card_le_two
      omega
    have hadj : (K₁.vertexLink 0).oneSkeleton.Adj a b :=
      oneSkeleton_vertexLink_adj_iff.mpr ⟨hab, ha0.symm, hb0.symm, hmem⟩
    have hlk₁ : (K₁.vertexLink 0).IsLinkCycle :=
      isInteriorVertex_iff.mp (hclosed₁.isInteriorVertex 0)
    have hdeg1 : ∀ u : Fin 7, u ≠ 0 →
        {w : Fin 7 | (K₁.vertexLink 0).oneSkeleton.Adj u w}.ncard = 2 := by
      intro u hu
      refine (PreAbstractSimplicialComplex.isLinkCycle_iff.mp hlk₁).2.2.2.2 u ?_
      rw [mem_vertices_vertexLink_iff, AbstractSimplicialComplex.oneSkeleton_adj]
      refine ⟨hu.symm, ?_⟩
      have himg : ({σ.symm 0, σ.symm u} : Finset (Fin 7)).image σ = {0, u} := by
        ext x; simp
      rw [← himg]
      exact (eq1.image_mem_iff _).mpr (hall_edges₀ _ _ (σ.symm.injective.ne hu.symm))
    have hadj_cycle : ∀ u : Fin 7, u ≠ 0 → (K₁.vertexLink 0).oneSkeleton.Adj u b →
        ({0, u, b} : Finset (Fin 7)) ∈
          ({{0, 1, 3}, {0, 1, 5}, {0, 2, 3}, {0, 2, 6}, {0, 4, 5}, {0, 4, 6}} :
            Finset (Finset (Fin 7))) := by
      intro u hu hub
      have hadj_known : ∀ (x y z : Fin 7), x ≠ 0 → y ≠ z →
          (K₁.vertexLink 0).oneSkeleton.Adj x y → (K₁.vertexLink 0).oneSkeleton.Adj x z →
          (K₁.vertexLink 0).oneSkeleton.Adj x b → b = y ∨ b = z := by
        intro x y z hx hyz hxy hxz hxb
        have hfin : ({w : Fin 7 | (K₁.vertexLink 0).oneSkeleton.Adj x w} : Set (Fin 7)).Finite :=
          Set.toFinite _
        have hsub : ({y, z} : Finset (Fin 7)) ⊆ hfin.toFinset := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [hfin.mem_toFinset]
          rcases hw with rfl | rfl <;> assumption
        have hce : ({y, z} : Finset (Fin 7)).card = hfin.toFinset.card := by
          rw [Finset.card_pair hyz, ← Set.ncard_coe_finset, hfin.coe_toFinset, hdeg1 x hx]
        have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
        have hbm : b ∈ ({y, z} : Finset (Fin 7)) := by
          rw [heq, hfin.mem_toFinset]
          exact hxb
        simpa using hbm
      have h13 : (K₁.vertexLink 0).oneSkeleton.Adj 1 3 :=
        oneSkeleton_vertexLink_adj_iff.mpr ⟨by decide, by decide, by decide, hzero_tris.1⟩
      have h15 : (K₁.vertexLink 0).oneSkeleton.Adj 1 5 :=
        oneSkeleton_vertexLink_adj_iff.mpr ⟨by decide, by decide, by decide, hzero_tris.2.2.2.2.2⟩
      have h23 : (K₁.vertexLink 0).oneSkeleton.Adj 2 3 :=
        oneSkeleton_vertexLink_adj_iff.mpr ⟨by decide, by decide, by decide, hzero_tris.2.1⟩
      have h26 : (K₁.vertexLink 0).oneSkeleton.Adj 2 6 :=
        oneSkeleton_vertexLink_adj_iff.mpr ⟨by decide, by decide, by decide, hzero_tris.2.2.1⟩
      have h31 : (K₁.vertexLink 0).oneSkeleton.Adj 3 1 := h13.symm
      have h32 : (K₁.vertexLink 0).oneSkeleton.Adj 3 2 := h23.symm
      have h45 : (K₁.vertexLink 0).oneSkeleton.Adj 4 5 :=
        oneSkeleton_vertexLink_adj_iff.mpr ⟨by decide, by decide, by decide, hzero_tris.2.2.2.2.1⟩
      have h46 : (K₁.vertexLink 0).oneSkeleton.Adj 4 6 :=
        oneSkeleton_vertexLink_adj_iff.mpr ⟨by decide, by decide, by decide, hzero_tris.2.2.2.1⟩
      have h51 : (K₁.vertexLink 0).oneSkeleton.Adj 5 1 := h15.symm
      have h54 : (K₁.vertexLink 0).oneSkeleton.Adj 5 4 := h45.symm
      have h62 : (K₁.vertexLink 0).oneSkeleton.Adj 6 2 := h26.symm
      have h64 : (K₁.vertexLink 0).oneSkeleton.Adj 6 4 := h46.symm
      fin_cases u
      · exact (hu rfl).elim
      · rcases hadj_known 1 3 5 (by decide) (by decide) h13 h15 hub with rfl | rfl <;> decide
      · rcases hadj_known 2 3 6 (by decide) (by decide) h23 h26 hub with rfl | rfl <;> decide
      · rcases hadj_known 3 1 2 (by decide) (by decide) h31 h32 hub with rfl | rfl <;> decide
      · rcases hadj_known 4 5 6 (by decide) (by decide) h45 h46 hub with rfl | rfl <;> decide
      · rcases hadj_known 5 1 4 (by decide) (by decide) h51 h54 hub with rfl | rfl <;> decide
      · rcases hadj_known 6 2 4 (by decide) (by decide) h62 h64 hub with rfl | rfl <;> decide
    exact hadj_cycle a ha0 hadj
  let m : ℕ := ((List.range 20).filter fun i ↦
    @decide (triFin7 (tri20.getD i (0, 0, 0)) ∈ K₁) (Classical.propDecidable _)).foldl
      (fun acc i ↦ acc ||| (1 <<< i)) 0
  have hm_bit : ∀ i < 20, m.testBit i = true ↔ triFin7 (tri20.getD i (0, 0, 0)) ∈ K₁ := by
    intro i hi
    have hfold : ∀ (L : List ℕ) (acc : ℕ),
        (L.foldl (fun a j ↦ a ||| (1 <<< j)) acc).testBit i = true ↔
          acc.testBit i = true ∨ i ∈ L := by
      intro L
      induction L with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc
        rw [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
          Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
        constructor
        · rintro ((hacc | ⟨hge, h1⟩) | hxs)
          · exact Or.inl hacc
          · have hix : i - x = 0 := by
              by_contra hne
              cases hd : i - x with
              | zero => exact hne hd
              | succ k =>
                rw [hd, Nat.testBit_succ] at h1
                simp at h1
            exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr hxs)
        · rintro (hacc | rfl | hxs)
          · exact Or.inl (Or.inl hacc)
          · exact Or.inl (Or.inr ⟨le_refl i, by simp⟩)
          · exact Or.inr hxs
    dsimp only [m]
    rw [hfold, Nat.zero_testBit]
    simp [List.mem_filter, List.mem_range, hi]
  have hm_lt : m < 2 ^ 20 := by
    have hfold : ∀ (L : List ℕ) (acc : ℕ), acc < 2 ^ 20 → (∀ x ∈ L, x < 20) →
        L.foldl (fun a j ↦ a ||| (1 <<< j)) acc < 2 ^ 20 := by
      intro L
      induction L with
      | nil => intro acc hacc _; exact hacc
      | cons x xs ih =>
        intro acc hacc hL
        simp only [List.foldl_cons]
        refine ih _ ?_ (fun y hy ↦ hL y (List.mem_cons_of_mem _ hy))
        have hx20 : x < 20 := hL x (List.mem_cons_self ..)
        have h1x : (1 <<< x) < 2 ^ 20 := by
          rw [Nat.one_shiftLeft]
          exact Nat.pow_lt_pow_right (by omega) hx20
        exact Nat.or_lt_two_pow hacc h1x
    exact hfold _ 0 (by decide) (fun x hx ↦ List.mem_range.mp (List.mem_filter.mp hx).1)
  have hex_tri20 : ∀ τ : Finset (Fin 7), τ.card = 3 →
      τ ⊆ ({1, 2, 3, 4, 5, 6} : Finset (Fin 7)) →
      ∃ i < 20, triFin7 (tri20.getD i (0, 0, 0)) = τ := by
    let F20 : Finset (Finset (Fin 7)) :=
      ((List.finRange 20).map fun j : Fin 20 ↦ triFin7 (tri20.getD j.1 (0, 0, 0))).toFinset
    have hF20_sub : F20 ⊆ ({1, 2, 3, 4, 5, 6} : Finset (Fin 7)).powersetCard 3 := by
      intro s hs
      simp only [F20, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and] at hs
      obtain ⟨j, rfl⟩ := hs
      exact Finset.mem_powersetCard.mpr (tri20_sub16_card3 j)
    have hnodup : ((List.finRange 20).map fun j : Fin 20 ↦
        triFin7 (tri20.getD j.1 (0, 0, 0))).Nodup :=
      (List.nodup_finRange 20).map fun a b hab ↦ tri20_inj a b hab
    have hF20_card : F20.card = 20 := by
      rw [List.toFinset_card_of_nodup hnodup, List.length_map, List.length_finRange]
    have hpow_card : (({1, 2, 3, 4, 5, 6} : Finset (Fin 7)).powersetCard 3).card = 20 := by
      rw [Finset.card_powersetCard]
      decide
    have hF20_eq : F20 = ({1, 2, 3, 4, 5, 6} : Finset (Fin 7)).powersetCard 3 :=
      Finset.eq_of_subset_of_card_le hF20_sub (by omega)
    intro τ hτ3 hsub16
    have hmem : τ ∈ F20 := hF20_eq ▸ Finset.mem_powersetCard.mpr ⟨hsub16, hτ3⟩
    simp only [F20, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and] at hmem
    obtain ⟨j, rfl⟩ := hmem
    exact ⟨j.1, j.2, rfl⟩
  have hm_exact : ∀ p ∈ pairs15, maskEdgeCount m p = pairTarget p := by
    intro p hp
    have hp_ne : p.1 ≠ p.2 := by
      simp only [pairs15, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;> decide
    have hp_nz : p.1 ≠ 0 ∧ p.2 ≠ 0 := by
      simp only [pairs15, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;> decide
    have hinc2 : (K₁.toPreAbstractSimplicialComplex.incidentFacets 2 {p.1, p.2}).ncard = 2 := by
      rw [← ncard_neighbors_vertexLink_eq_incidentFacets (K := K₁) hp_ne]
      have hlk₁ : (K₁.vertexLink p.1).IsLinkCycle :=
        isInteriorVertex_iff.mp (hclosed₁.isInteriorVertex p.1)
      refine (PreAbstractSimplicialComplex.isLinkCycle_iff.mp hlk₁).2.2.2.2 p.2 ?_
      rw [mem_vertices_vertexLink_iff, AbstractSimplicialComplex.oneSkeleton_adj]
      refine ⟨hp_ne, ?_⟩
      have himg : ({σ.symm p.1, σ.symm p.2} : Finset (Fin 7)).image σ = {p.1, p.2} := by
        ext x; simp
      rw [← himg]
      exact (eq1.image_mem_iff _).mpr (hall_edges₀ _ _ (σ.symm.injective.ne hp_ne))
    have hinc_split :
        (K₁.toPreAbstractSimplicialComplex.incidentFacets 2 {p.1, p.2}).ncard =
          (if pairTarget p = 1 then 1 else 0) + maskEdgeCount m p := by
      have hfin_inc :
          (K₁.toPreAbstractSimplicialComplex.incidentFacets 2 {p.1, p.2}).Finite :=
        Set.toFinite _
      let S_all := hfin_inc.toFinset
      let S_zero := S_all.filter fun τ ↦ (0 : Fin 7) ∈ τ
      let S_nz := S_all.filter fun τ ↦ (0 : Fin 7) ∉ τ
      have hcard_split : S_all.card = S_zero.card + S_nz.card := by
        simpa [S_zero, S_nz] using
          (Finset.card_filter_add_card_filter_not (p := fun τ ↦ (0 : Fin 7) ∈ τ) (s := S_all)).symm
      have hzero_card : S_zero.card = if pairTarget p = 1 then 1 else 0 := by
        have hzero_eq : S_zero =
            ({{0, 1, 3}, {0, 1, 5}, {0, 2, 3}, {0, 2, 6}, {0, 4, 5}, {0, 4, 6}} :
              Finset (Finset (Fin 7))).filter fun τ ↦ ({p.1, p.2} : Finset (Fin 7)) ⊆ τ := by
          ext τ
          simp only [S_zero, S_all, Finset.mem_filter, hfin_inc.mem_toFinset,
            PreAbstractSimplicialComplex.mem_incidentFacets_iff, mem_toPreAbstractSimplicialComplex]
          refine ⟨fun ⟨⟨hτK, hpτ, hτ3⟩, h0τ⟩ ↦ ?_, fun ⟨hτ6, hpτ⟩ ↦ ?_⟩
          · obtain ⟨a, b, hτab⟩ : ∃ a b : Fin 7, τ = {0, a, b} := by
              have hsub0 : ({0} : Finset (Fin 7)) ⊆ τ := Finset.singleton_subset_iff.mpr h0τ
              have hcard2 : (τ \ {0}).card = 2 := by
                rw [Finset.card_sdiff_of_subset hsub0, hτ3, Finset.card_singleton]
              obtain ⟨a, b, _, hs2ab⟩ := Finset.card_eq_two.mp hcard2
              refine ⟨a, b, ?_⟩
              have hunion : {0} ∪ (τ \ {0}) = τ := Finset.union_sdiff_of_subset hsub0
              rw [hs2ab] at hunion
              ext x
              rw [← hunion]
              simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
            rw [hτab] at hτK hτ3 hpτ
            rw [hτab]
            exact ⟨hzero_only a b hτK hτ3, hpτ⟩
          · have h6p := six_tris_props τ hτ6
            refine ⟨⟨?_, hpτ, h6p.1⟩, h6p.2⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hτ6
            rcases hτ6 with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hzero_tris.1
            · exact hzero_tris.2.2.2.2.2
            · exact hzero_tris.2.1
            · exact hzero_tris.2.2.1
            · exact hzero_tris.2.2.2.2.1
            · exact hzero_tris.2.2.2.1
        rw [hzero_eq]
        simp only [pairs15, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;> decide
      have hnz_card : S_nz.card = maskEdgeCount m p := by
        let idxList :=
          (List.range 20).filter fun i ↦ m.testBit i && triHasPair (tri20.getD i (0, 0, 0)) p
        have hnodup_idx : idxList.Nodup := List.Nodup.filter _ List.nodup_range
        have hbij : S_nz = (idxList.map fun i ↦ triFin7 (tri20.getD i (0, 0, 0))).toFinset := by
          ext τ
          simp only [S_nz, S_all, Finset.mem_filter, hfin_inc.mem_toFinset,
            PreAbstractSimplicialComplex.mem_incidentFacets_iff, mem_toPreAbstractSimplicialComplex,
            List.mem_toFinset, List.mem_map, idxList, List.mem_filter, List.mem_range,
            Bool.and_eq_true]
          refine ⟨fun ⟨⟨hτK, hpτ, hτ3⟩, h0τ⟩ ↦ ?_, ?_⟩
          · have hsub16 : τ ⊆ ({1, 2, 3, 4, 5, 6} : Finset (Fin 7)) := by
              intro x hx
              have hx0 : x ≠ 0 := fun h ↦ h0τ (h ▸ hx)
              fin_cases x
              · exact absurd rfl hx0
              · simp
              · simp
              · simp
              · simp
              · simp
              · simp
            obtain ⟨i, hi20, htri_eq⟩ := hex_tri20 τ hτ3 hsub16
            have hpair_ok : triHasPair (tri20.getD i (0, 0, 0)) p = true :=
              tri20_hasPair_of_sub (j := ⟨i, hi20⟩) hp (htri_eq ▸ hpτ)
            refine ⟨i, ⟨hi20, ?_, hpair_ok⟩, htri_eq⟩
            rw [hm_bit i hi20, htri_eq]
            exact hτK
          · rintro ⟨i, ⟨hi20, hbit, hpair_ok⟩, rfl⟩
            rw [hm_bit i hi20] at hbit
            have hprops := tri20_props_of_hasPair (j := ⟨i, hi20⟩) hp hpair_ok
            exact ⟨⟨hbit, hprops.2.1, hprops.2.2⟩, hprops.1⟩
        have hinj_map :
            Set.InjOn (fun i ↦ triFin7 (tri20.getD i (0, 0, 0))) {i | i ∈ idxList} := by
          intro i hi j hj hij
          have hi20 : i < 20 := List.mem_range.mp (List.mem_filter.mp hi).1
          have hj20 : j < 20 := List.mem_range.mp (List.mem_filter.mp hj).1
          exact congrArg Fin.val (tri20_inj ⟨i, hi20⟩ ⟨j, hj20⟩ hij)
        rw [hbij, List.toFinset_card_of_nodup (hnodup_idx.map_on hinj_map), List.length_map]
        rfl
      have hS_all :
          S_all.card = (K₁.toPreAbstractSimplicialComplex.incidentFacets 2 {p.1, p.2}).ncard := by
        rw [← Set.ncard_coe_finset, hfin_inc.coe_toFinset]
      rw [← hS_all, hcard_split, hzero_card, hnz_card]
    have hpt : pairTarget p = 1 ∨ pairTarget p = 2 := by
      dsimp only [pairTarget]
      split <;> simp
    rcases hpt with hp1 | hp2
    · rw [hp1] at hinc_split ⊢
      norm_num at hinc_split
      omega
    · rw [hp2] at hinc_split ⊢
      norm_num at hinc_split
      omega
  have hm_mem : m ∈ validMasks := mem_validMasks_of_exact m hm_lt hm_exact
  rw [validMasks_eq] at hm_mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem
  have hfaces_mask : ∀ σ : Finset (Fin 7), σ.card = 3 → (σ ∈ K₁ ↔ σ ∈ maskToFaces m) := by
    intro σ hσ3
    by_cases h0σ : (0 : Fin 7) ∈ σ
    · obtain ⟨a, b, hσab⟩ : ∃ a b : Fin 7, σ = {0, a, b} := by
        have hsub0 : ({0} : Finset (Fin 7)) ⊆ σ := Finset.singleton_subset_iff.mpr h0σ
        have hcard2 : (σ \ {0}).card = 2 := by
          rw [Finset.card_sdiff_of_subset hsub0, hσ3, Finset.card_singleton]
        obtain ⟨a, b, _, hs2ab⟩ := Finset.card_eq_two.mp hcard2
        refine ⟨a, b, ?_⟩
        have hunion : {0} ∪ (σ \ {0}) = σ := Finset.union_sdiff_of_subset hsub0
        rw [hs2ab] at hunion
        ext x
        rw [← hunion]
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      rw [hσab] at hσ3 ⊢
      refine ⟨fun hK ↦ ?_, fun hF ↦ ?_⟩
      · simp only [maskToFaces, Finset.mem_union]
        exact Or.inl (hzero_only a b hK hσ3)
      · simp only [maskToFaces, Finset.mem_union, List.mem_toFinset, List.mem_map,
          List.mem_filter, List.mem_range] at hF
        rcases hF with h6 | ⟨i, ⟨hi20, _⟩, htri_eq⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h6
          rcases h6 with h | h | h | h | h | h <;> rw [h]
          · exact hzero_tris.1
          · exact hzero_tris.2.2.2.2.2
          · exact hzero_tris.2.1
          · exact hzero_tris.2.2.1
          · exact hzero_tris.2.2.2.2.1
          · exact hzero_tris.2.2.2.1
        · exfalso
          have h0_not := tri20_zero_notMem ⟨i, hi20⟩
          rw [htri_eq] at h0_not
          exact h0_not (by simp)
    · have hsub16 : σ ⊆ ({1, 2, 3, 4, 5, 6} : Finset (Fin 7)) := by
        intro x hx
        have hx0 : x ≠ 0 := fun h ↦ h0σ (h ▸ hx)
        fin_cases x
        · exact absurd rfl hx0
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp
      obtain ⟨i, hi20, rfl⟩ := hex_tri20 σ hσ3 hsub16
      simp only [maskToFaces, Finset.mem_union, List.mem_toFinset, List.mem_map,
        List.mem_filter, List.mem_range]
      refine ⟨fun hK ↦ Or.inr ⟨i, ⟨hi20, ?_⟩, rfl⟩, fun hF ↦ ?_⟩
      · rw [hm_bit i hi20]
        exact hK
      · rcases hF with h6 | ⟨j, ⟨hj20, hbit⟩, htri_eq⟩
        · exfalso
          have h0_not := tri20_zero_notMem ⟨i, hi20⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at h6
          rcases h6 with h | h | h | h | h | h <;> (rw [h] at h0_not; exact h0_not (by simp))
        · rw [hm_bit j hj20, htri_eq] at hbit
          exact hbit
  have htorus_orient : torusK7.IsCombinatoriallyOrientable :=
    (isTorusTriangulation_iff.mp isTorusTriangulation_torusK7).2.1
  have horient₁ : K₁.IsCombinatoriallyOrientable := by
    rcases hm_mem with hm1 | hm2
    · rw [hm1, maskToFaces_403994] at hfaces_mask
      have hK₁_eq : K₁ = torusK7 := by
        have h1 := pure_two_eq_ofTriangles hclosed₁ _ torus7_cover torus7_card3 hfaces_mask
        refine SetLike.ext fun τ ↦ ?_
        rw [h1]
        change τ ∈ (ofTriangles _ torus7_cover).faces ↔ τ ∈ torusK7.faces
        rw [ofTriangles_def, torusK7_def]
      rw [hK₁_eq]
      exact htorus_orient
    · rw [hm2, maskToFaces_361798, maskToFaces_403994] at hfaces_mask
      let F_refl : Finset (Finset (Fin 7)) :=
        ({{0, 1, 3}, {0, 1, 5}, {0, 2, 3}, {0, 2, 6}, {0, 4, 5}, {0, 4, 6}, {1, 2, 4},
          {1, 2, 6}, {1, 3, 4}, {1, 5, 6}, {2, 3, 5}, {2, 4, 5}, {3, 4, 6}, {3, 5, 6}} :
          Finset (Finset (Fin 7))).image (fun t ↦ t.map refl7.toEmbedding)
      have hrefl_inv : ∀ y : Fin 7, refl7.symm (refl7.symm y) = y := fun y ↦ by
        fin_cases y <;> decide
      have hK₁_eq : K₁ = mapComplex refl7 torusK7 := by
        have h1 := pure_two_eq_ofTriangles hclosed₁ F_refl refl_torus7_cover
          refl_torus7_card3 (fun τ hτ3 ↦ hfaces_mask τ hτ3)
        refine SetLike.ext fun τ ↦ ?_
        rw [h1]
        change τ ∈ (ofTriangles F_refl refl_torus7_cover).faces ↔
          τ.map refl7.symm.toEmbedding ∈ torusK7.faces
        rw [ofTriangles_def, torusK7_def]
        simp only [Set.mem_ofPred_eq, F_refl, Finset.map_nonempty]
        constructor
        · rintro ⟨hτne, t, ht, hsub⟩
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
          refine ⟨hτne, s, hs, ?_⟩
          intro y hy
          rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
          rcases Finset.mem_map.mp (hsub hx) with ⟨z, hz, hzx⟩
          simp only [Equiv.toEmbedding_apply] at hzx
          simp only [Equiv.toEmbedding_apply, ← hzx, Equiv.symm_apply_apply]
          exact hz
        · rintro ⟨hτne, t, ht, hsub⟩
          refine ⟨hτne, t.map refl7.toEmbedding, Finset.mem_image.mpr ⟨t, ht, rfl⟩, ?_⟩
          intro x hx
          have hx_map : refl7.symm.toEmbedding x ∈ τ.map refl7.symm.toEmbedding :=
            Finset.mem_map.mpr ⟨x, hx, rfl⟩
          exact Finset.mem_map.mpr ⟨refl7.symm x, hsub hx_map, refl7.apply_symm_apply x⟩
      rw [hK₁_eq]
      exact (isCombinatoriallyOrientable_iff_of_simplicialEquiv (mapComplexEquiv refl7 torusK7)).mpr
        htorus_orient
  exact (isCombinatoriallyOrientable_iff_of_simplicialEquiv eq0).mp
    ((isCombinatoriallyOrientable_iff_of_simplicialEquiv eq1).mp horient₁)

/-- No $7$-vertex simplicial complex satisfies the combinatorial Klein bottle conditions. -/
theorem not_isCombinatorialKleinBottleTriangulation_of_natCard_eq_seven
    {K : AbstractSimplicialComplex ι} (hcard : Nat.card ι = 7) :
    ¬ IsCombinatorialKleinBottleTriangulation K := fun hkb ↦
  let ⟨hclosed, hnonorient, hchi⟩ := isCombinatorialKleinBottleTriangulation_iff.mp hkb
  hnonorient (isCombinatoriallyOrientable_of_isClosedSurfaceTriangulation_seven hclosed hchi hcard)

/-- No $7$-vertex simplicial complex can triangulate the Klein bottle
(`IsKleinBottleTriangulation K`, i.e., `|K| ≃ₜ KleinBottleQuotient`). -/
theorem not_isKleinBottleTriangulation_of_natCard_eq_seven
    {K : AbstractSimplicialComplex ι} (hcard : Nat.card ι = 7) :
    ¬ IsKleinBottleTriangulation K := fun hkb ↦
  not_isCombinatorialKleinBottleTriangulation_of_natCard_eq_seven hcard hkb.toCombinatorial

/-- Every combinatorial Klein bottle triangulation has at least $8$ vertices. -/
theorem eight_le_natCard_of_isCombinatorialKleinBottleTriangulation
    {K : AbstractSimplicialComplex ι} (hkb : IsCombinatorialKleinBottleTriangulation K) :
    8 ≤ Nat.card ι := by
  let ⟨hclosed, _, hchi⟩ := isCombinatorialKleinBottleTriangulation_iff.mp hkb
  have h7 := seven_le_natCard_of_isClosedSurfaceTriangulation_eulerChar_zero hclosed hchi
  have hne7 : Nat.card ι ≠ 7 := fun hcard ↦
    not_isCombinatorialKleinBottleTriangulation_of_natCard_eq_seven hcard hkb
  omega

/-- Every topological triangulation of the Klein bottle has at least $8$ vertices
(`TriangulationsV274.tex` lines 480–483). -/
theorem eight_le_natCard_of_isKleinBottleTriangulation
    {K : AbstractSimplicialComplex ι} (hkb : IsKleinBottleTriangulation K) :
    8 ≤ Nat.card ι :=
  eight_le_natCard_of_isCombinatorialKleinBottleTriangulation hkb.toCombinatorial

/-- The minimum number of vertices of a combinatorial Klein bottle triangulation is $8$. -/
theorem combinatorialKleinBottleMinVertices_eq_eight :
    combinatorialKleinBottleMinVertices = 8 := by
  rw [combinatorialKleinBottleMinVertices_def]
  refine le_antisymm ?_ ?_
  · refine Nat.sInf_le ⟨Fin 8, kleinBottle8,
      isCombinatorialKleinBottleTriangulation_kleinBottle8, by simp⟩
  · refine le_csInf ⟨8, Fin 8, kleinBottle8,
      isCombinatorialKleinBottleTriangulation_kleinBottle8, by simp⟩ ?_
    rintro n ⟨ι, K, hkb, rfl⟩
    exact eight_le_natCard_of_isCombinatorialKleinBottleTriangulation hkb

/-- The minimum number of vertices of a simplicial triangulation of the Klein bottle is
$V_{\min}(K) = 8$ (`TriangulationsV274.tex` lines 450, 483). -/
theorem kleinBottleMinVertices_eq_eight : kleinBottleMinVertices = 8 := by
  rw [kleinBottleMinVertices_def]
  refine le_antisymm ?_ ?_
  · refine Nat.sInf_le ⟨Fin 8, kleinBottle8, isKleinBottleTriangulation_kleinBottle8, by simp⟩
  · refine le_csInf ⟨8, Fin 8, kleinBottle8, isKleinBottleTriangulation_kleinBottle8, by simp⟩ ?_
    rintro n ⟨ι, K, hkb, rfl⟩
    exact eight_le_natCard_of_isKleinBottleTriangulation hkb

end MinimalVertexBound

/-! ### 2. Exact cyclic chromatic number $\xi(T) = 9$ and Theorem 2 -/

section CyclicChromaticKleinBottle8

/-- Color assignment in $\mathbb{Z}/9\mathbb{Z}$ for the $16$ faces of Cervone's $8$-vertex
Klein bottle triangulation `kleinBottle8` (Eq. (27), Figure 2). -/
@[nolint defsWithUnderscore]
def kbColorOfFace (σ : Finset (Fin 8)) : Fin 9 :=
  if σ = {0, 1, 2} ∨ σ = {3, 5, 7} then 0
  else if σ = {0, 1, 3} ∨ σ = {2, 5, 6} then 1
  else if σ = {0, 2, 4} ∨ σ = {1, 6, 7} then 2
  else if σ = {0, 3, 5} ∨ σ = {1, 4, 6} then 3
  else if σ = {0, 4, 5} ∨ σ = {2, 3, 7} then 4
  else if σ = {1, 3, 4} ∨ σ = {2, 6, 7} then 5
  else if σ = {1, 5, 7} ∨ σ = {2, 3, 4} then 6
  else if σ = {4, 5, 6} then 7
  else 8

/-- An explicit $9$-color cyclic coloration of `kleinBottle8` (Eq. (27), Figure 2). -/
@[nolint defsWithUnderscore]
def kleinBottle8Coloring (σ : Face2 kleinBottle8) : Fin 9 :=
  kbColorOfFace σ.1

/-- `kleinBottle8Coloring` is a valid cyclic coloration of `kleinBottle8`. -/
theorem isCyclicColoration_kleinBottle8Coloring :
    IsCyclicColoration kleinBottle8 kleinBottle8Coloring := by
  let faces16 : List (Finset (Fin 8)) :=
    [{0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {0, 3, 5}, {0, 4, 5}, {1, 2, 5}, {1, 3, 4}, {1, 4, 6},
     {1, 5, 7}, {1, 6, 7}, {2, 3, 4}, {2, 3, 7}, {2, 5, 6}, {2, 6, 7}, {3, 5, 7}, {4, 5, 6}]
  have hchk : faces16.all (fun s₁ ↦ faces16.all fun s₂ ↦
      !(decide (kbColorOfFace s₁ = kbColorOfFace s₂) && decide (s₁ ≠ s₂)) ||
      decide (Disjoint s₁ s₂)) = true := by decide
  have hmem16 : ∀ t ∈ kleinBottle8Faces, t ∈ faces16 := by
    intro t ht
    simp only [kleinBottle8Faces_def, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> decide
  refine (isCyclicColoration_iff_disjoint kleinBottle8 kleinBottle8Coloring).mpr ?_
  intro σ₁ σ₂ hne hcol
  have h1 : σ₁.1 ∈ faces16 := by
    have hm : σ₁.1 ∈ kleinBottle8.faces := σ₁.2.1
    rw [kleinBottle8_def] at hm
    obtain ⟨_, t, ht, hsub⟩ := hm
    have ht3 : t.card = 3 := by
      simp only [kleinBottle8Faces_def, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> decide
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [σ₁.2.2, ht3])
    exact heq ▸ hmem16 t ht
  have h2 : σ₂.1 ∈ faces16 := by
    have hm : σ₂.1 ∈ kleinBottle8.faces := σ₂.2.1
    rw [kleinBottle8_def] at hm
    obtain ⟨_, t, ht, hsub⟩ := hm
    have ht3 : t.card = 3 := by
      simp only [kleinBottle8Faces_def, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> decide
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [σ₂.2.2, ht3])
    exact heq ▸ hmem16 t ht
  have hall := List.all_eq_true.mp (List.all_eq_true.mp hchk σ₁.1 h1) σ₂.1 h2
  by_cases hdisj : Disjoint σ₁.1 σ₂.1
  · exact hdisj
  · exfalso
    have h1' : decide (kbColorOfFace σ₁.1 = kbColorOfFace σ₂.1) = true := decide_eq_true hcol
    have h2' : decide (σ₁.1 ≠ σ₂.1) = true := decide_eq_true (Subtype.coe_ne_coe.mpr hne)
    have h3' : decide (Disjoint σ₁.1 σ₂.1) = false := decide_eq_false hdisj
    rw [h1', h2', h3'] at hall
    simp at hall

/-- The cyclic chromatic number of `kleinBottle8` satisfies $\xi(T) \leq 9$ (Eq. (27)). -/
theorem cyclicChromaticNumber_kleinBottle8_le_nine :
    cyclicChromaticNumber kleinBottle8 ≤ 9 :=
  (cyclicChromaticNumber_le_iff kleinBottle8 9).mpr
    ⟨kleinBottle8Coloring, isCyclicColoration_kleinBottle8Coloring⟩

/-- In any cyclic coloration of `kleinBottle8`, each color class contains at most $2$ faces
(Eq. (29)). -/
theorem card_fiber_le_two_of_isCyclicColoration_kleinBottle8 {α : Type*}
    {c : Face2 kleinBottle8 → α} (hc : IsCyclicColoration kleinBottle8 c) (a : α) :
    {σ : Face2 kleinBottle8 | c σ = a}.ncard ≤ 2 := by
  have hfin : ({σ : Face2 kleinBottle8 | c σ = a} : Set (Face2 kleinBottle8)).Finite :=
    Set.toFinite _
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  by_contra hgt
  push Not at hgt
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  have hdisj : (S : Set (Face2 kleinBottle8)).PairwiseDisjoint (fun σ ↦ σ.1) := by
    intro σ₁ h₁ σ₂ h₂ hne
    have hc₁ : c σ₁ = a := by
      simpa using hfin.mem_toFinset.mp (hSsub h₁)
    have hc₂ : c σ₂ = a := by
      simpa using hfin.mem_toFinset.mp (hSsub h₂)
    exact (isCyclicColoration_iff_disjoint kleinBottle8 c).mp hc σ₁ σ₂ hne (hc₁.trans hc₂.symm)
  have hunion_card : (S.biUnion fun σ ↦ σ.1).card = 9 := by
    rw [Finset.card_biUnion hdisj]
    have hsum3 : ∑ σ ∈ S, σ.1.card = ∑ _ ∈ S, 3 := Finset.sum_congr rfl fun σ _ ↦ σ.2.2
    rw [hsum3, Finset.sum_const, hScard]
    norm_num
  have hle8 : (S.biUnion fun σ ↦ σ.1).card ≤ 8 := by
    simpa using Finset.card_le_univ (S.biUnion fun σ ↦ σ.1)
  omega

private def face125 : Face2 kleinBottle8 :=
  ⟨{1, 2, 5}, by
    change ({1, 2, 5} : Finset (Fin 8)) ∈ kleinBottle8.faces
    rw [kleinBottle8_def]
    exact ⟨by decide, {1, 2, 5}, by decide, Finset.Subset.rfl⟩,
    by decide⟩

private lemma not_disjoint_face125 (σ : Face2 kleinBottle8) : ¬ Disjoint face125.1 σ.1 := by
  have hm : σ.1 ∈ kleinBottle8.faces := σ.2.1
  rw [kleinBottle8_def] at hm
  obtain ⟨_, t, ht, hsub⟩ := hm
  have ht3 : t.card = 3 := by
    simp only [kleinBottle8Faces_def, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> decide
  have hσt : σ.1 = t := Finset.eq_of_subset_of_card_le hsub (by rw [σ.2.2, ht3])
  rw [face125, hσt]
  simp only [kleinBottle8Faces_def, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> decide

/-- Any cyclic coloration of `kleinBottle8` requires at least $9$ colors (Eq. (30)). -/
theorem nine_le_cyclicChromaticNumber_kleinBottle8 :
    9 ≤ cyclicChromaticNumber kleinBottle8 := by
  rw [le_cyclicChromaticNumber_iff]
  rintro k hk ⟨c, hc⟩
  classical
  have hcard_f2 : Fintype.card (Face2 kleinBottle8) = 16 := by
    have hv8 : kleinBottle8.faceCount 0 = 8 := by
      rw [kleinBottle8.faceCount_zero_eq_natCard]
      simp
    have hchi8 := eulerChar_kleinBottle8
    have := isClosedSurfaceTriangulation_kleinBottle8.faceCount_two_eq
    rw [← Nat.card_eq_fintype_card, natCard_face2_eq_faceCount]
    omega
  let i₀ := c face125
  have hfiber_i₀ : (Finset.univ.filter fun σ : Face2 kleinBottle8 ↦ c σ = i₀).card = 1 := by
    have heq : (Finset.univ.filter fun σ : Face2 kleinBottle8 ↦ c σ = i₀) = {face125} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hcol ↦ ?_, fun h ↦ h ▸ rfl⟩
      by_contra hne
      exact not_disjoint_face125 σ
        ((isCyclicColoration_iff_disjoint kleinBottle8 c).mp hc face125 σ (Ne.symm hne) hcol.symm)
    rw [heq, Finset.card_singleton]
  have hfiber_le2 :
      ∀ i : Fin k, (Finset.univ.filter fun σ : Face2 kleinBottle8 ↦ c σ = i).card ≤ 2 := by
    intro i
    have hfin : ({σ : Face2 kleinBottle8 | c σ = i} : Set (Face2 kleinBottle8)).Finite :=
      Set.toFinite _
    have hnc := card_fiber_le_two_of_isCyclicColoration_kleinBottle8 hc i
    rw [← hfin.coe_toFinset, Set.ncard_coe_finset] at hnc
    have hset : hfin.toFinset = Finset.univ.filter fun σ : Face2 kleinBottle8 ↦ c σ = i := by
      ext σ; simp
    rwa [hset] at hnc
  have hsum_all :
      ∑ i : Fin k, (Finset.univ.filter fun σ : Face2 kleinBottle8 ↦ c σ = i).card = 16 := by
    rw [← hcard_f2]
    symm
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun i : Fin k ↦ (Finset.univ.filter fun σ : Face2 kleinBottle8 ↦ c σ = i).card)
    (Finset.mem_univ i₀)
  have hrest_le :
      ∑ i ∈ Finset.univ.erase i₀, (Finset.univ.filter fun σ : Face2 kleinBottle8 ↦ c σ = i).card ≤
        2 * (k - 1) := by
    calc
      ∑ i ∈ Finset.univ.erase i₀, (Finset.univ.filter fun σ : Face2 kleinBottle8 ↦ c σ = i).card ≤
          ∑ _ ∈ Finset.univ.erase i₀, 2 :=
        Finset.sum_le_sum fun i _ ↦ hfiber_le2 i
      _ = (Finset.univ.erase i₀).card * 2 := by simp
      _ = 2 * (k - 1) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
        ring
  omega

/-- The cyclic chromatic number of Cervone's $8$-vertex Klein bottle triangulation is
$\xi(T) = 9$ (`TriangulationsV274.tex` lines 485, 522). -/
theorem cyclicChromaticNumber_kleinBottle8_eq_nine :
    cyclicChromaticNumber kleinBottle8 = 9 :=
  le_antisymm cyclicChromaticNumber_kleinBottle8_le_nine nine_le_cyclicChromaticNumber_kleinBottle8

/-- **Theorem 2**: Disproof of the first Chen–Lawrencenko
conjecture on the Klein bottle. There exists a finite, vertex-minimal simplicial triangulation $T$
of the Klein bottle (with $|T| \cong [0, 1]^2 / {\sim}$ and $|V(T)| = V_{\min}(K) = 8$) whose
cyclic chromatic number satisfies $\xi(T) = 9 > 8 = |V(T)|$. -/
theorem exists_minimal_kleinBottleTriangulation_counterexample :
    ∃ (ι : Type) (_ : Fintype ι) (T : AbstractSimplicialComplex ι),
      IsKleinBottleTriangulation T ∧
      Nonempty (KleinBottleQuotient ≃ₜ AbstractSimplicialComplex.Realization T) ∧
      Fintype.card ι = kleinBottleMinVertices ∧
      Fintype.card ι < cyclicChromaticNumber T ∧
      cyclicChromaticNumber T = 9 :=
  ⟨Fin 8, inferInstance, kleinBottle8, isKleinBottleTriangulation_kleinBottle8,
    ⟨kleinBottle8RealizationHomeomorph⟩,
    by simp [kleinBottleMinVertices_eq_eight],
    by simp [cyclicChromaticNumber_kleinBottle8_eq_nine],
    cyclicChromaticNumber_kleinBottle8_eq_nine⟩

end CyclicChromaticKleinBottle8

end Papers.arxiv_2608_06863
