module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Lau, Ken Ono, "Modularity of Point
   Counts for the Curves $X^a=Y^b$: New Rogers--Ramanujan Identities", arXiv:2608.05480,
   https://arxiv.org/abs/2608.05480. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2608_05480.SupernomialBoundary

import Mathlib.Tactic.Ring

/-!
# Binary-Word Fiber Identity and Internal Block Inversions

This module formalizes the binary-word statistics $J_a, J_z$, the fiber generating function
`\eqref{eq:Jgf}`, Lemma 3.5 (`\label{lem:internal}`, `\eqref{eq:internal}`), and the Figure 3
multitableau example (`\label{fig:multitableau}`) of Kenny Lau and Ken Ono, *"Modularity of Point
Counts for the Curves $X^a = Y^b$: New Rogers–Ramanujan Identities"* (`arXiv:2608.05480v1`) under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_05480

/-! ### §3.3 Binary-word statistics $J_a, J_z$, fiber identity `\eqref{eq:Jgf}`, and Lemma 3.5 -/

/-- Binary-word inversion count of the indicator word of `P` along the ordered subset `E`. -/
def subsetWordInv {n : ℕ} (E P : Finset (Fin n)) : ℕ :=
  SymmetricFunction.wordInv (fun k : Fin E.card ↦
    if (E.orderIsoOfFin rfl k).1 ∈ P then 1 else 0)

theorem subsetWordInv_def {n : ℕ} (E P : Finset (Fin n)) :
    subsetWordInv E P = SymmetricFunction.wordInv (fun k : Fin E.card ↦
      if (E.orderIsoOfFin rfl k).1 ∈ P then 1 else 0) := by rfl

private theorem subsetWordInv_eq_card {n : ℕ} (E P : Finset (Fin n)) :
    subsetWordInv E P = ((E ×ˢ E).filter fun q ↦ q.1 < q.2 ∧ q.1 ∈ P ∧ q.2 ∉ P).card := by
  let e : Fin E.card ≃o E := E.orderIsoOfFin rfl
  rw [subsetWordInv_def, SymmetricFunction.wordInv_def]
  refine Finset.card_bij (fun p _ ↦ ((e p.1).1, (e p.2).1))
    (fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨_, hp12, hp1, hp2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(e p.1).2, (e p.2).2⟩,
        e.strictMono hp12, ?_, ?_⟩
      · split_ifs at hp1 with h1 <;> [exact h1; contradiction]
      · split_ifs at hp2 with h2 <;> [contradiction; exact h2])
    (fun _ _ _ _ h ↦ Prod.ext (e.injective (Subtype.ext (congrArg Prod.fst h)))
      (e.injective (Subtype.ext (congrArg Prod.snd h))))
    fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqpr, hq12, hq1, hq2⟩
      rcases Finset.mem_product.mp hqpr with ⟨hq1E, hq2E⟩
      refine ⟨(e.symm ⟨q.1, hq1E⟩, e.symm ⟨q.2, hq2E⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.symm.strictMono hq12, ?_, ?_⟩,
        Prod.ext (congrArg Subtype.val (e.apply_symm_apply _))
          (congrArg Subtype.val (e.apply_symm_apply _))⟩
      · have h1 : (E.orderIsoOfFin rfl (e.symm ⟨q.1, hq1E⟩)).1 = q.1 :=
          congrArg Subtype.val (e.apply_symm_apply ⟨q.1, hq1E⟩)
        rw [h1, ite_eq_left_iff.mpr fun h ↦ absurd hq1 h]
      · have h2 : (E.orderIsoOfFin rfl (e.symm ⟨q.2, hq2E⟩)).1 = q.2 :=
          congrArg Subtype.val (e.apply_symm_apply ⟨q.2, hq2E⟩)
        rw [h2, ite_eq_right_iff.mpr fun h ↦ absurd h hq2]

private theorem sum_pow_subsetWordInv_eq_qBinom {R : Type*} [CommRing R] (q : R) {n : ℕ}
    (E : Finset (Fin n)) (k : ℕ) :
    ∑ P ∈ E.powersetCard k, q ^ subsetWordInv E P = QAnalogue.qBinom q E.card k := by
  let e : Fin E.card ≃o E := E.orderIsoOfFin rfl
  let emb : Fin E.card ↪ Fin n := ⟨fun i ↦ (e i).1, fun a b h ↦ e.injective (Subtype.ext h)⟩
  rw [SymmetricFunction.qBinom_eq_sum_wordInv q E.card k]
  refine Finset.sum_bij (fun P _ i ↦ if emb i ∈ P then 1 else 0)
    (fun P hP ↦ ?_) (fun P₁ hP₁ P₂ hP₂ h ↦ ?_) (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
  · rcases Finset.mem_powersetCard.mp hP with ⟨hPE, hPc⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPc ▸ Finset.card_bij (fun i _ ↦ emb i)
      (fun i hi ↦ by
        have h1 := (Finset.mem_filter.mp hi).2; by_contra hm; simp [hm] at h1)
      (fun _ _ _ _ heq ↦ emb.injective heq) fun a ha ↦ by
        have hemb : emb (e.symm ⟨a, hPE ha⟩) = a :=
          congrArg Subtype.val (e.apply_symm_apply ⟨a, hPE ha⟩)
        exact ⟨e.symm ⟨a, hPE ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp; rw [hemb, ite_eq_left_iff.mpr fun h ↦ absurd ha h]⟩, hemb⟩⟩
  · rcases Finset.mem_powersetCard.mp hP₁ with ⟨hP₁E, _⟩
    rcases Finset.mem_powersetCard.mp hP₂ with ⟨hP₂E, _⟩
    ext a; constructor <;> intro ha
    · have hi := congrFun h (e.symm ⟨a, hP₁E ha⟩)
      have hemb : emb (e.symm ⟨a, hP₁E ha⟩) = a :=
        congrArg Subtype.val (e.apply_symm_apply ⟨a, hP₁E ha⟩)
      rw [hemb, ite_eq_left_iff.mpr fun h0 ↦ absurd ha h0] at hi
      by_contra hnot; simp [hnot] at hi
    · have hi := congrFun h (e.symm ⟨a, hP₂E ha⟩)
      have hemb : emb (e.symm ⟨a, hP₂E ha⟩) = a :=
        congrArg Subtype.val (e.apply_symm_apply ⟨a, hP₂E ha⟩)
      rw [hemb, ite_eq_left_iff.mpr fun h0 ↦ absurd ha h0] at hi
      by_contra hnot; simp [hnot] at hi
  · refine ⟨(Finset.univ.filter fun i : Fin E.card ↦ w i = 1).map emb,
      Finset.mem_powersetCard.mpr ⟨fun a ha ↦ by
          rcases Finset.mem_map.mp ha with ⟨i, _, rfl⟩; exact (e i).2,
        by rw [Finset.card_map, (Finset.mem_filter.mp hw).2]⟩, funext fun i ↦ ?_⟩
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
    split_ifs with h
    · exact h.symm
    · have := (w i).isLt; ext; omega

/-- Binary-word statistic $J_a(T)$ on the adjoined $s$-block (`main.tex:1244–1245`). -/
def statJa (ℓ : ℕ) {s : ℕ} (ua : Fin s → ℕ) : ℕ :=
  ∑ i : Fin ℓ,
    subsetWordInv (Finset.univ.filter fun p : Fin s ↦ (i : ℕ) ≤ ua p)
      (Finset.univ.filter fun p : Fin s ↦ (i : ℕ) + 1 ≤ ua p)

theorem statJa_def (ℓ : ℕ) {s : ℕ} (ua : Fin s → ℕ) :
    statJa ℓ ua = ∑ i : Fin ℓ,
      subsetWordInv (Finset.univ.filter fun p : Fin s ↦ (i : ℕ) ≤ ua p)
        (Finset.univ.filter fun p : Fin s ↦ (i : ℕ) + 1 ≤ ua p) := by rfl

/-- Binary-word statistic $J_z(T)$ on the $\beta$-block (`main.tex:1245–1246`). -/
def statJz {ℓ : ℕ} (r : Fin ℓ → ℕ) (uz : Fin (numBetaRows r) → ℕ) : ℕ :=
  ∑ i : Fin ℓ,
    subsetWordInv
      (Finset.univ.filter fun p : Fin (numBetaRows r) ↦
        (i : ℕ) + 1 ≤ betaBlockLen r p ∧ ¬ (i : ℕ) + 2 ≤ uz p)
      (Finset.univ.filter fun p : Fin (numBetaRows r) ↦ (i : ℕ) + 1 ≤ uz p)

theorem statJz_def {ℓ : ℕ} (r : Fin ℓ → ℕ) (uz : Fin (numBetaRows r) → ℕ) :
    statJz r uz = ∑ i : Fin ℓ,
      subsetWordInv
        (Finset.univ.filter fun p : Fin (numBetaRows r) ↦
          (i : ℕ) + 1 ≤ betaBlockLen r p ∧ ¬ (i : ℕ) + 2 ≤ uz p)
        (Finset.univ.filter fun p : Fin (numBetaRows r) ↦ (i : ℕ) + 1 ≤ uz p) := by rfl

/-- Identification of $J_a(T)$ with internal block inversions `schillingBlockInv ua`. -/
theorem statJa_eq_schillingBlockInv {ℓ s : ℕ} {ua : Fin s → ℕ} (hua : ∀ p, ua p ≤ ℓ) :
    statJa ℓ ua = SymmetricFunction.schillingBlockInv ua := by
  rw [statJa_def, SymmetricFunction.schillingBlockInv_def]
  simp_rw [subsetWordInv_eq_card]
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun q hqi hqj ↦ by
    rcases Finset.mem_filter.mp hqi with ⟨hqiE, _, _, hq2i⟩
    rcases Finset.mem_filter.mp hqj with ⟨hqjE, _, _, hq2j⟩
    have hi2 := (Finset.mem_filter.mp (Finset.mem_product.mp hqiE).2).2
    have hj2 := (Finset.mem_filter.mp (Finset.mem_product.mp hqjE).2).2
    simp at hq2i hq2j; exact hij (Fin.ext (by omega)))]
  congr 1; ext ⟨p₁, p₂⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_product]
  exact ⟨fun ⟨_, _, h12, h1, h2⟩ ↦ ⟨h12, by omega⟩, fun ⟨h12, hlt⟩ ↦
    ⟨⟨ua p₂, lt_of_lt_of_le hlt (hua p₁)⟩, ⟨by dsimp; omega, le_rfl⟩, h12,
      by dsimp; omega, by dsimp; omega⟩⟩

/-- Identification of $J_z(T)$ with internal block inversions `schillingBlockInv uz`. -/
theorem statJz_eq_schillingBlockInv {ℓ : ℕ} {r : Fin ℓ → ℕ}
    {uz : Fin (numBetaRows r) → ℕ} (huz : ∀ p, uz p ≤ betaBlockLen r p) :
    statJz r uz = SymmetricFunction.schillingBlockInv uz := by
  rw [statJz_def, SymmetricFunction.schillingBlockInv_def]
  simp_rw [subsetWordInv_eq_card]
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun q hqi hqj ↦ by
    rcases Finset.mem_filter.mp hqi with ⟨hqiE, _, hq1i, _⟩
    rcases Finset.mem_filter.mp hqj with ⟨hqjE, _, hq1j, _⟩
    have hi1 := (Finset.mem_filter.mp (Finset.mem_product.mp hqiE).1).2.2
    have hj1 := (Finset.mem_filter.mp (Finset.mem_product.mp hqjE).1).2.2
    have hi1' := (Finset.mem_filter.mp hq1i).2
    have hj1' := (Finset.mem_filter.mp hq1j).2
    exact hij (Fin.ext (by omega)))]
  congr 1; ext ⟨p₁, p₂⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_product]
  exact ⟨fun ⟨_, ⟨⟨_, h1n⟩, _⟩, h12, h1, h2⟩ ↦ ⟨h12, by omega⟩, fun ⟨h12, hlt⟩ ↦ by
    have hp₁_le : uz p₁ ≤ ℓ := (huz p₁).trans (betaBlockLen_bounds r p₁).2
    have hmono := monotone_betaBlockLen r (le_of_lt h12); have huz₁ := huz p₁
    exact ⟨⟨uz p₁ - 1, by omega⟩, ⟨⟨by dsimp; omega, by dsimp; omega⟩,
      ⟨by dsimp; omega, by dsimp; omega⟩⟩, h12, by dsimp; omega, by dsimp; omega⟩⟩

private def boxFinset {m : ℕ} (E : Finset (Fin m)) (L : Fin m → ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset fun p ↦ if p ∈ E then Finset.range (L p + 1) else {0}

private lemma mem_boxFinset {m : ℕ} {E : Finset (Fin m)} {L u : Fin m → ℕ} :
    u ∈ boxFinset E L ↔ (∀ p ∈ E, u p ≤ L p) ∧ ∀ p ∉ E, u p = 0 := by
  simp only [boxFinset, Fintype.mem_piFinset]; constructor
  · intro h; refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · have := h p; simp only [hp, ↓reduceIte, Finset.mem_range, Nat.lt_succ_iff] at this; exact this
    · have := h p; simp only [hp, ↓reduceIte, Finset.mem_singleton] at this; exact this
  · rintro ⟨h1, h2⟩ p; by_cases hp : p ∈ E
    · simp only [hp, ↓reduceIte, Finset.mem_range, Nat.lt_succ_iff]; exact h1 p hp
    · simp only [hp, ↓reduceIte, Finset.mem_singleton]; exact h2 p hp

private def blockInvOn {m : ℕ} (A : Finset (Fin m)) (u : Fin m → ℕ) : ℕ :=
  ((A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧ u p.2 < u p.1).card

private theorem sum_pow_blockInvOn_monotone {R : Type*} [CommRing R] (q : R) {m ℓ : ℕ}
    (A : Finset (Fin m)) {L : Fin m → ℕ}
    (hL : ∀ p₁ ∈ A, ∀ p₂ ∈ A, p₁ ≤ p₂ → L p₁ ≤ L p₂) (hℓ : ∀ p ∈ A, L p ≤ ℓ) (z : Fin ℓ → ℕ)
    (hz : ∀ i : Fin ℓ,
      (if h : (i : ℕ) + 1 < ℓ then z ⟨(i : ℕ) + 1, h⟩ else 0) ≤ z i ∧
        z i ≤ (A.filter fun p ↦ (i : ℕ) + 1 ≤ L p).card) :
    (∑ u ∈ (boxFinset A L).filter
        (fun u ↦ ∀ i : Fin ℓ, (A.filter fun p ↦ (i : ℕ) + 1 ≤ u p).card = z i),
      q ^ blockInvOn A u) =
      ∏ i : Fin ℓ,
        QAnalogue.qBinom q
          ((A.filter fun p ↦ (i : ℕ) + 1 ≤ L p).card -
            if h : (i : ℕ) + 1 < ℓ then z ⟨(i : ℕ) + 1, h⟩ else 0)
          (z i - if h : (i : ℕ) + 1 < ℓ then z ⟨(i : ℕ) + 1, h⟩ else 0) := by
  induction ℓ generalizing A L with
  | zero =>
    have hL0 : ∀ p ∈ A, L p = 0 := fun p hp ↦ Nat.eq_zero_of_le_zero (hℓ p hp)
    have hset : ((boxFinset A L).filter
        (fun u ↦ ∀ i : Fin 0, (A.filter fun p ↦ (i : ℕ) + 1 ≤ u p).card = z i)) =
        {fun _ ↦ 0} := by
      ext u; simp only [Finset.mem_filter, mem_boxFinset, IsEmpty.forall_iff, and_true,
        Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ funext fun p ↦ if hp : p ∈ A then by
          have := h1 p hp; have := hL0 p hp; omega
        else h2 p hp, fun h ↦ ⟨fun _ _ ↦ by simp [h], fun _ _ ↦ by simp [h]⟩⟩
    rw [hset, Finset.sum_singleton, blockInvOn]; simp
  | succ ℓ ih =>
    let Ctop := A.filter fun p ↦ ℓ + 1 ≤ L p
    let ztop := z (Fin.last ℓ)
    let z' : Fin ℓ → ℕ := fun i ↦ z i.castSucc - ztop
    have hztop_le : ∀ i : Fin (ℓ + 1), ztop ≤ z i := fun i ↦ by
      suffices ∀ d : ℕ, ∀ j : Fin (ℓ + 1), ℓ - (j : ℕ) = d → ztop ≤ z j from this (ℓ - i) i rfl
      intro d; induction d with
      | zero => intro j hj; rw [show j = Fin.last ℓ from Fin.ext (by have := j.isLt; simp; omega)]
      | succ d ihd =>
        intro j hj; have hlt : (j : ℕ) + 1 < ℓ + 1 := by omega
        have hstep := (hz j).1; simp only [hlt, ↓reduceDIte] at hstep
        exact (ihd ⟨(j : ℕ) + 1, hlt⟩ (by dsimp; omega)).trans hstep
    let F := (boxFinset A L).filter
      (fun u ↦ ∀ i : Fin (ℓ + 1), (A.filter fun p ↦ (i : ℕ) + 1 ≤ u p).card = z i)
    let topS : (Fin m → ℕ) → Finset (Fin m) := fun u ↦ A.filter fun p ↦ u p = ℓ + 1
    have hmaps : ∀ u ∈ F, topS u ∈ Ctop.powersetCard ztop := fun u hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨huR, huZ⟩
      have huL := (mem_boxFinset.mp huR).1
      have heq : topS u = A.filter fun p ↦ (Fin.last ℓ : ℕ) + 1 ≤ u p := by
        ext p; simp only [topS, Finset.mem_filter, Fin.val_last]
        exact ⟨fun ⟨hA, h⟩ ↦ ⟨hA, by omega⟩, fun ⟨hA, h⟩ ↦ ⟨hA, by
          have := huL p hA; have := hℓ p hA; omega⟩⟩
      refine Finset.mem_powersetCard.mpr ⟨fun p hp ↦ ?_, by rw [heq]; exact huZ (Fin.last ℓ)⟩
      rcases Finset.mem_filter.mp hp with ⟨hA, hpeq⟩
      exact Finset.mem_filter.mpr ⟨hA, by have := huL p hA; omega⟩
    rw [show ((boxFinset A L).filter fun u ↦ ∀ i : Fin (ℓ + 1),
        (A.filter fun p ↦ (i : ℕ) + 1 ≤ u p).card = z i) = F from rfl,
      ← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfiber : ∀ S ∈ Ctop.powersetCard ztop,
        ∑ u ∈ F.filter (fun u ↦ topS u = S), q ^ blockInvOn A u =
          q ^ subsetWordInv Ctop S * ∏ i : Fin ℓ,
            QAnalogue.qBinom q ((A.filter fun p ↦ (i : ℕ) + 1 ≤ L p).card -
                if h : (i : ℕ) + 1 < ℓ + 1 then z ⟨(i : ℕ) + 1, h⟩ else 0)
              (z i.castSucc - if h : (i : ℕ) + 1 < ℓ + 1 then z ⟨(i : ℕ) + 1, h⟩ else 0) := by
      intro S hS; rcases Finset.mem_powersetCard.mp hS with ⟨hSC, hScard⟩
      have hSA : S ⊆ A := hSC.trans (Finset.filter_subset _ _)
      let A' := A \ S
      let L' : Fin m → ℕ := fun p ↦ min (L p) ℓ
      have hL'_mono : ∀ p₁ ∈ A', ∀ p₂ ∈ A', p₁ ≤ p₂ → L' p₁ ≤ L' p₂ :=
        fun p₁ h1 p₂ h2 h12 ↦ min_le_min_right ℓ
          (hL p₁ (Finset.sdiff_subset h1) p₂ (Finset.sdiff_subset h2) h12)
      have hL'_card : ∀ i : Fin ℓ,
          (A'.filter fun p ↦ (i : ℕ) + 1 ≤ L' p).card =
            (A.filter fun p ↦ (i : ℕ) + 1 ≤ L p).card - ztop := fun i ↦ by
        have hsub : S ⊆ A.filter fun p ↦ (i : ℕ) + 1 ≤ L p := fun p hp ↦ by
          have hpC : ℓ + 1 ≤ L p := (Finset.mem_filter.mp (hSC hp)).2
          exact Finset.mem_filter.mpr ⟨hSA hp, by have := i.isLt; omega⟩
        rw [← hScard, ← Finset.card_sdiff_of_subset hsub]
        congr 1; ext p; simp only [A', L', Finset.mem_filter, Finset.mem_sdiff, Nat.le_min]
        have := i.isLt
        exact ⟨fun ⟨⟨hA, hS⟩, hL, _⟩ ↦ ⟨⟨hA, hL⟩, hS⟩,
          fun ⟨⟨hA, hL⟩, hS⟩ ↦ ⟨⟨hA, hS⟩, hL, by omega⟩⟩
      have hz' : ∀ i : Fin ℓ,
          (if h : (i : ℕ) + 1 < ℓ then z' ⟨(i : ℕ) + 1, h⟩ else 0) ≤ z' i ∧
            z' i ≤ (A'.filter fun p ↦ (i : ℕ) + 1 ≤ L' p).card := fun i ↦ by
        refine ⟨?_, by rw [hL'_card]; exact Nat.sub_le_sub_right (hz i.castSucc).2 ztop⟩
        split_ifs with hlt
        · have hstep := (hz i.castSucc).1
          rw [dite_eq_left_of_eq_true (eq_true (by simp only [Fin.val_castSucc]; omega))] at hstep
          exact Nat.sub_le_sub_right hstep ztop
        · exact Nat.zero_le _
      have hprod_eq :
          (∏ i : Fin ℓ, QAnalogue.qBinom q
            ((A'.filter fun p ↦ (i : ℕ) + 1 ≤ L' p).card -
              if h : (i : ℕ) + 1 < ℓ then z' ⟨(i : ℕ) + 1, h⟩ else 0)
            (z' i - if h : (i : ℕ) + 1 < ℓ then z' ⟨(i : ℕ) + 1, h⟩ else 0)) =
          ∏ i : Fin ℓ, QAnalogue.qBinom q
            ((A.filter fun p ↦ (i : ℕ) + 1 ≤ L p).card -
              if h : (i : ℕ) + 1 < ℓ + 1 then z ⟨(i : ℕ) + 1, h⟩ else 0)
            (z i.castSucc - if h : (i : ℕ) + 1 < ℓ + 1 then z ⟨(i : ℕ) + 1, h⟩ else 0) :=
        Finset.prod_congr rfl fun i _ ↦ by
          rw [hL'_card]; dsimp [z']; by_cases hlt : (i : ℕ) + 1 < ℓ
          · have hlt' : (i : ℕ) + 1 < ℓ + 1 := Nat.lt_succ_of_lt hlt
            simp only [hlt, hlt', ↓reduceDIte]
            have h1 := hztop_le i.castSucc; have h2 := hztop_le ⟨(i : ℕ) + 1, hlt'⟩
            have h3 := (hz i.castSucc).2
            have h4 := (hz i.castSucc).1; simp only [Fin.val_castSucc, hlt', ↓reduceDIte] at h4
            congr 1 <;> omega
          · have hlt' : (i : ℕ) + 1 < ℓ + 1 := by omega
            have hlast : (⟨(i : ℕ) + 1, hlt'⟩ : Fin (ℓ + 1)) = Fin.last ℓ :=
              Fin.ext (by have := i.isLt; simp; omega)
            simp only [hlt, hlt', ↓reduceDIte, Nat.sub_zero, hlast]; rfl
      rw [← hprod_eq, ← ih A' hL'_mono (fun _ _ ↦ min_le_right _ _) z' hz', Finset.mul_sum]
      refine Finset.sum_bij (fun u _ p ↦ if p ∈ S then 0 else u p)
        (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_) (fun v hv ↦ ?_) fun u hu ↦ ?_
      · rcases Finset.mem_filter.mp hu with ⟨huF, huS⟩
        rcases Finset.mem_filter.mp huF with ⟨huR, huZ⟩
        rcases mem_boxFinset.mp huR with ⟨huL, hu0⟩
        refine Finset.mem_filter.mpr ⟨mem_boxFinset.mpr ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩, fun i ↦ ?_⟩
        · rcases Finset.mem_sdiff.mp hp with ⟨hpA, hpS⟩
          have hne : u p ≠ ℓ + 1 := fun h ↦ hpS (huS ▸ Finset.mem_filter.mpr ⟨hpA, h⟩)
          have := huL p hpA; have := hℓ p hpA; simp [hpS, L']; omega
        · by_cases hpS : p ∈ S
          · simp [hpS]
          · have hpnA : p ∉ A := fun h ↦ hp (Finset.mem_sdiff.mpr ⟨h, hpS⟩)
            simp [hpS, hu0 p hpnA]
        · have huTop : ∀ p ∈ S, u p = ℓ + 1 := fun p hp ↦ by
            have hp' : p ∈ topS u := huS.symm ▸ hp
            exact (Finset.mem_filter.mp hp').2
          have hsub : S ⊆ A.filter fun p ↦ (i : ℕ) + 1 ≤ u p := fun p hp ↦
            Finset.mem_filter.mpr ⟨hSA hp, by have := huTop p hp; have := i.isLt; omega⟩
          have hfeq : (A'.filter fun p ↦ (i : ℕ) + 1 ≤ if p ∈ S then 0 else u p) =
              (A.filter fun p ↦ (i : ℕ) + 1 ≤ u p) \ S := by
            ext p; simp only [A', Finset.mem_filter, Finset.mem_sdiff]
            by_cases hpS : p ∈ S
            · simp only [hpS, ↓reduceIte, not_true_eq_false, and_false, false_and]
            · simp only [hpS, ↓reduceIte, not_false_eq_true, and_true]
          dsimp [z']; rw [hfeq, Finset.card_sdiff_of_subset hsub, hScard, ← huZ i.castSucc]; rfl
      · rcases Finset.mem_filter.mp hu₁ with ⟨_, hu₁S⟩
        rcases Finset.mem_filter.mp hu₂ with ⟨_, hu₂S⟩
        funext p; by_cases hp : p ∈ S
        · have hp1 : p ∈ topS u₁ := hu₁S.symm ▸ hp
          have hp2 : p ∈ topS u₂ := hu₂S.symm ▸ hp
          have h1 := (Finset.mem_filter.mp hp1).2
          have h2 := (Finset.mem_filter.mp hp2).2
          omega
        · simpa [hp] using congrFun heq p
      · rcases Finset.mem_filter.mp hv with ⟨hvR, hvZ⟩
        rcases mem_boxFinset.mp hvR with ⟨hvL, hv0⟩
        let u : Fin m → ℕ := fun p ↦ if p ∈ S then ℓ + 1 else v p
        have huS : topS u = S := by
          ext p; simp only [topS, u, Finset.mem_filter]; by_cases hpS : p ∈ S
          · simp [hpS, hSA hpS]
          · by_cases hpA : p ∈ A
            · have := hvL p (Finset.mem_sdiff.mpr ⟨hpA, hpS⟩); dsimp [L'] at this
              simp [hpS]; omega
            · have := hv0 p (fun h ↦ hpA (Finset.sdiff_subset h)); simp [hpS, hpA]
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨mem_boxFinset.mpr ⟨fun p hpA ↦ ?_, fun p hpnA ↦ ?_⟩, fun i ↦ ?_⟩, huS⟩,
          funext fun p ↦ ?_⟩
        · by_cases hpS : p ∈ S
          · have hpC : ℓ + 1 ≤ L p := (Finset.mem_filter.mp (hSC hpS)).2
            simp [u, hpS, hpC]
          · have := hvL p (Finset.mem_sdiff.mpr ⟨hpA, hpS⟩); dsimp [L'] at this
            simp only [u, hpS, ↓reduceIte]; omega
        · have hpS : p ∉ S := fun h ↦ hpnA (hSA h)
          have hpA' : p ∉ A' := fun h ↦ hpnA (Finset.sdiff_subset h)
          simp [u, hpS, hv0 p hpA']
        · refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · change (A.filter fun p ↦ (Fin.last ℓ : ℕ) + 1 ≤ u p).card = ztop
            rw [← hScard, ← huS]; congr 1; ext p
            simp only [topS, Finset.mem_filter, Fin.val_last, u]
            by_cases hpS : p ∈ S
            · simp [hpS, hSA hpS]
            · by_cases hpA : p ∈ A
              · have := hvL p (Finset.mem_sdiff.mpr ⟨hpA, hpS⟩); dsimp [L'] at this
                simp [hpS]; omega
              · simp [hpA]
          · have huTop : ∀ p ∈ S, u p = ℓ + 1 := fun p hp ↦ by
              have hp' : p ∈ topS u := huS.symm ▸ hp
              exact (Finset.mem_filter.mp hp').2
            have hsub : S ⊆ A.filter fun p ↦ (j : ℕ) + 1 ≤ u p := fun p hp ↦
              Finset.mem_filter.mpr ⟨hSA hp, by have := huTop p hp; have := j.isLt; omega⟩
            have hdiff : (A.filter fun p ↦ (j : ℕ) + 1 ≤ u p) \ S =
                A'.filter fun p ↦ (j : ℕ) + 1 ≤ v p := by
              ext p; simp only [A', u, Finset.mem_sdiff, Finset.mem_filter]
              by_cases hpS : p ∈ S
              · have := huTop p hpS; have := j.isLt; simp [hpS]
              · simp [hpS]
            have hcard := congrArg Finset.card hdiff
            have hsub_le : ztop ≤ (A.filter fun p ↦ (j : ℕ) + 1 ≤ u p).card :=
              hScard ▸ Finset.card_le_card hsub
            rw [Finset.card_sdiff_of_subset hsub, hScard, hvZ j] at hcard
            have hle := hztop_le j.castSucc; dsimp [z'] at hcard
            simp only [Fin.val_castSucc]; omega
        · by_cases hpS : p ∈ S
          · simp [u, hpS, hv0 p (fun h ↦ (Finset.mem_sdiff.mp h).2 hpS)]
          · simp [u, hpS]
      · rcases Finset.mem_filter.mp hu with ⟨huF, huS⟩
        have huL := (mem_boxFinset.mp (Finset.mem_filter.mp huF).1).1
        rw [← pow_add]; congr 1
        let G := (A ×ˢ A).filter fun q ↦ q.1 < q.2 ∧ u q.2 < u q.1
        have hsplit :
            G.card = (G.filter fun q ↦ q.1 ∈ S).card + (G.filter fun q ↦ q.1 ∉ S).card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
          congr 1; ext q; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        rw [blockInvOn, subsetWordInv_eq_card, blockInvOn,
          show ((A ×ˢ A).filter fun q ↦ q.1 < q.2 ∧ u q.2 < u q.1) = G from rfl, hsplit]
        congr 1
        · congr 1; ext ⟨p₁, p₂⟩; simp only [G, Finset.mem_filter, Finset.mem_product]; constructor
          · rintro ⟨⟨⟨h1A, h2A⟩, h12, hlt⟩, h1S⟩
            have h1top : p₁ ∈ topS u := huS.symm ▸ h1S
            have h1eq : u p₁ = ℓ + 1 := (Finset.mem_filter.mp h1top).2
            have h2nS : p₂ ∉ S := fun h2S ↦ by
              have h2top : p₂ ∈ topS u := huS.symm ▸ h2S
              have h2eq : u p₂ = ℓ + 1 := (Finset.mem_filter.mp h2top).2; omega
            have h1L : ℓ + 1 ≤ L p₁ := by have := huL p₁ h1A; omega
            exact ⟨⟨Finset.mem_filter.mpr ⟨h1A, h1L⟩,
              Finset.mem_filter.mpr ⟨h2A, h1L.trans (hL p₁ h1A p₂ h2A (le_of_lt h12))⟩⟩,
              h12, h1S, h2nS⟩
          · rintro ⟨⟨h1C, h2C⟩, h12, h1S, h2nS⟩
            have h1A := (Finset.mem_filter.mp h1C).1; have h2A := (Finset.mem_filter.mp h2C).1
            have h1top : p₁ ∈ topS u := huS.symm ▸ h1S
            have h1eq : u p₁ = ℓ + 1 := (Finset.mem_filter.mp h1top).2
            have h2ne : u p₂ ≠ ℓ + 1 := fun h ↦
              h2nS (huS ▸ Finset.mem_filter.mpr ⟨h2A, h⟩)
            have := huL p₂ h2A; have := hℓ p₂ h2A
            exact ⟨⟨⟨h1A, h2A⟩, h12, by omega⟩, h1S⟩
        · congr 1; ext ⟨p₁, p₂⟩
          simp only [G, A', Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]; constructor
          · rintro ⟨⟨⟨h1A, h2A⟩, h12, hlt⟩, h1nS⟩
            have h2nS : p₂ ∉ S := fun h2S ↦ by
              have h2top : p₂ ∈ topS u := huS.symm ▸ h2S
              have h2eq : u p₂ = ℓ + 1 := (Finset.mem_filter.mp h2top).2
              have := huL p₁ h1A; have := hℓ p₁ h1A; omega
            exact ⟨⟨⟨h1A, h1nS⟩, ⟨h2A, h2nS⟩⟩, h12, by simp [h1nS, h2nS, hlt]⟩
          · rintro ⟨⟨⟨h1A, h1nS⟩, ⟨h2A, h2nS⟩⟩, h12, hlt⟩
            simp only [h1nS, h2nS, ↓reduceIte] at hlt; exact ⟨⟨⟨h1A, h2A⟩, h12, hlt⟩, h1nS⟩
    rw [Finset.sum_congr rfl hfiber, ← Finset.sum_mul, sum_pow_subsetWordInv_eq_qBinom,
      Fin.prod_univ_castSucc, mul_comm]
    congr 1
    simp only [Ctop, ztop, Fin.val_last, lt_irrefl, ↓reduceDIte, Nat.sub_zero]

/-- **Fiber generating function `\eqref{eq:Jgf}`**: for any admissible `(a, z)`, summing
$q^{J_a(T) + J_z(T)}$ over all two-block multitableaux with level counts `(a, z)` evaluates to
`fermionicWeightB q r s a z`. -/
theorem sum_pow_statJa_add_statJz_eq_fermionicWeightB {R : Type*} [CommRing R] (q : R)
    {ℓ s : ℕ} {r : Fin ℓ → ℕ} (hr : Antitone r) {a z : Fin ℓ → ℕ} (hadm : AdmissibleAZ r s a z) :
    (∑ p ∈ ((Fintype.piFinset fun _ : Fin s ↦ Finset.range (ℓ + 1)).filter
          (fun ua ↦ levelCountS ℓ ua = a)) ×ˢ
        ((Fintype.piFinset fun p ↦ Finset.range (betaBlockLen r p + 1)).filter
          (fun uz ↦ levelCountBeta uz = z)),
      q ^ (statJa ℓ p.1 + statJz r p.2)) =
      fermionicWeightB q r s a z := by
  simp_rw [pow_add]; rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
  have ha_le : ∀ i : Fin ℓ, a i ≤ s := fun i ↦ by
    suffices ∀ m (hm : m < ℓ), a ⟨m, hm⟩ ≤ s from this i.1 i.2
    intro m; induction m with
    | zero => intro hm; simpa using (admissibleAZ_iff.mp hadm).1 ⟨0, hm⟩
    | succ m ih =>
      intro hm; have hstep := (admissibleAZ_iff.mp hadm).1 ⟨m + 1, hm⟩
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hstep
      exact hstep.trans (ih (by omega))
  let za : Fin ℓ → ℕ := fun i ↦ s - a (Fin.rev i)
  have hza : ∀ i : Fin ℓ,
      (if h : (i : ℕ) + 1 < ℓ then za ⟨(i : ℕ) + 1, h⟩ else 0) ≤ za i ∧
        za i ≤ (Finset.univ.filter fun _ : Fin s ↦ (i : ℕ) + 1 ≤ ℓ).card := fun i ↦ by
    refine ⟨?_, by rw [Finset.filter_true_of_mem fun _ _ ↦ Nat.succ_le_of_lt i.isLt,
        Finset.card_univ, Fintype.card_fin]; exact Nat.sub_le _ _⟩
    split_ifs with hlt
    · have hrev_ne : (Fin.rev i : ℕ) ≠ 0 := by simp; omega
      have hstep := (admissibleAZ_iff.mp hadm).1 (Fin.rev i)
      simp only [hrev_ne, ↓reduceIte] at hstep
      have hrev_succ : (⟨(i : ℕ) + 1, hlt⟩ : Fin ℓ).rev = ⟨(Fin.rev i : ℕ) - 1, by omega⟩ :=
        Fin.ext (by simp; omega)
      dsimp [za]; rw [hrev_succ]; exact Nat.sub_le_sub_left hstep s
    · exact Nat.zero_le _
  have hJa_aux := sum_pow_blockInvOn_monotone q (Finset.univ : Finset (Fin s)) (L := fun _ ↦ ℓ)
    (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) za hza
  have hJa : (∑ ua ∈ (Fintype.piFinset fun _ : Fin s ↦ Finset.range (ℓ + 1)).filter
      (fun ua ↦ levelCountS ℓ ua = a), q ^ statJa ℓ ua) =
      ∏ i : Fin ℓ,
        QAnalogue.qBinom q (if (i : ℕ) = 0 then s else a ⟨(i : ℕ) - 1, by omega⟩) (a i) := by
    trans ∑ w ∈ (boxFinset (Finset.univ : Finset (Fin s)) (fun _ ↦ ℓ)).filter
        (fun w ↦ ∀ i : Fin ℓ, (Finset.univ.filter fun p ↦ (i : ℕ) + 1 ≤ w p).card = za i),
        q ^ blockInvOn Finset.univ w
    · refine Finset.sum_bij (fun ua _ p ↦ ℓ - ua (Fin.rev p)) (fun ua hua ↦ ?_)
        (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_) (fun w hw ↦ ?_) fun ua hua ↦ ?_
      · rcases Finset.mem_filter.mp hua with ⟨huaR, huaA⟩
        have hua_le : ∀ q, ua q ≤ ℓ := fun q ↦
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp huaR q))
        refine Finset.mem_filter.mpr ⟨mem_boxFinset.mpr
            ⟨fun p _ ↦ by omega, fun p hp ↦ by simp at hp⟩, fun i ↦ ?_⟩
        have hcomp : (Finset.univ.filter fun p : Fin s ↦ (i : ℕ) + 1 ≤ ℓ - ua (Fin.rev p)).card =
            (Finset.univ.filter fun q : Fin s ↦ ¬ (Fin.rev i : ℕ) + 1 ≤ ua q).card :=
          Finset.card_bij (fun p _ ↦ Fin.rev p)
            (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := (Finset.mem_filter.mp hp).2; simp only [Fin.val_rev]; omega⟩)
            (fun _ _ _ _ h ↦ Fin.rev_injective h) fun q hq ↦
              ⟨Fin.rev q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hq' := (Finset.mem_filter.mp hq).2; have hle := hua_le q
                simp only [Fin.val_rev] at hq' ⊢; rw [Fin.rev_rev]; omega⟩, Fin.rev_rev q⟩
        have hsdiff : (Finset.univ.filter fun q : Fin s ↦ ¬ (Fin.rev i : ℕ) + 1 ≤ ua q) =
            Finset.univ \ Finset.univ.filter fun q : Fin s ↦ (Fin.rev i : ℕ) + 1 ≤ ua q := by
          ext q; simp
        rw [hcomp, hsdiff, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, ← levelCountS_apply, huaA]
      · rcases Finset.mem_filter.mp hu₁ with ⟨hu₁R, _⟩
        rcases Finset.mem_filter.mp hu₂ with ⟨hu₂R, _⟩
        funext q
        have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hu₁R q))
        have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hu₂R q))
        have h := congrFun heq (Fin.rev q); simp only [Fin.rev_rev] at h; omega
      · rcases Finset.mem_filter.mp hw with ⟨hwR, hwZ⟩
        have hw_le : ∀ p, w p ≤ ℓ := fun p ↦ (mem_boxFinset.mp hwR).1 p (Finset.mem_univ p)
        refine ⟨fun q ↦ ℓ - w (Fin.rev q), Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun q ↦
            Finset.mem_range.mpr (by omega), funext fun j ↦ ?_⟩,
          funext fun p ↦ by have := hw_le p; simp; omega⟩
        rw [levelCountS_apply]
        have hcomp : (Finset.univ.filter fun q : Fin s ↦ (j : ℕ) + 1 ≤ ℓ - w (Fin.rev q)).card =
            (Finset.univ.filter fun p : Fin s ↦ ¬ (Fin.rev j : ℕ) + 1 ≤ w p).card :=
          Finset.card_bij (fun q _ ↦ Fin.rev q)
            (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := (Finset.mem_filter.mp hq).2; simp only [Fin.val_rev]; omega⟩)
            (fun _ _ _ _ h ↦ Fin.rev_injective h) fun p hp ↦
              ⟨Fin.rev p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hp' := (Finset.mem_filter.mp hp).2; have hle := hw_le p
                simp only [Fin.val_rev] at hp' ⊢; rw [Fin.rev_rev]; omega⟩, Fin.rev_rev p⟩
        have hsdiff : (Finset.univ.filter fun p : Fin s ↦ ¬ (Fin.rev j : ℕ) + 1 ≤ w p) =
            Finset.univ \ Finset.univ.filter fun p : Fin s ↦ (Fin.rev j : ℕ) + 1 ≤ w p := by
          ext p; simp
        rw [hcomp, hsdiff, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hwZ (Fin.rev j)]
        dsimp [za]; rw [Fin.rev_rev]; exact Nat.sub_sub_self (ha_le j)
      · rcases Finset.mem_filter.mp hua with ⟨huaR, _⟩
        have hua_le : ∀ q, ua q ≤ ℓ := fun q ↦
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp huaR q))
        rw [statJa_eq_schillingBlockInv hua_le, SymmetricFunction.schillingBlockInv_def, blockInvOn]
        congr 1; exact Finset.card_bij (fun q _ ↦ (Fin.rev q.2, Fin.rev q.1))
          (fun q hq ↦ by
            rcases Finset.mem_filter.mp hq with ⟨_, h12, hlt⟩
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
                Fin.rev_lt_rev.mpr h12, by have := hua_le q.1; have := hua_le q.2; simp; omega⟩)
          (fun _ _ _ _ h ↦ Prod.ext (Fin.rev_injective (congrArg Prod.snd h))
            (Fin.rev_injective (congrArg Prod.fst h)))
          fun p hp ↦ by
            rcases Finset.mem_filter.mp hp with ⟨_, h12, hlt⟩
            exact ⟨(Fin.rev p.2, Fin.rev p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Fin.rev_lt_rev.mpr h12, by
                dsimp only; have := hua_le (Fin.rev p.2); have := hua_le (Fin.rev p.1); omega⟩,
              by simp⟩
    rw [hJa_aux, ← Equiv.prod_comp Fin.revPerm]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hs : (Finset.univ.filter fun _ : Fin s ↦ (Fin.rev i : ℕ) + 1 ≤ ℓ).card = s := by
      rw [Finset.filter_true_of_mem fun _ _ ↦ Nat.succ_le_of_lt (Fin.rev i).isLt,
        Finset.card_univ, Fintype.card_fin]
    change QAnalogue.qBinom q ((Finset.univ.filter fun _ : Fin s ↦ (Fin.rev i : ℕ) + 1 ≤ ℓ).card -
        if h : (Fin.rev i : ℕ) + 1 < ℓ then za ⟨(Fin.rev i : ℕ) + 1, h⟩ else 0)
      (za (Fin.rev i) - if h : (Fin.rev i : ℕ) + 1 < ℓ then za ⟨(Fin.rev i : ℕ) + 1, h⟩ else 0) = _
    rw [hs]; by_cases hi0 : (i : ℕ) = 0
    · have hnot : ¬ (Fin.rev i : ℕ) + 1 < ℓ := by
        have := i.isLt; simp [Fin.val_rev, hi0]; omega
      simp only [hi0, ↓reduceIte, hnot, ↓reduceDIte, Nat.sub_zero, za, Fin.rev_rev]
      exact QAnalogue.qBinom_sub_self q (ha_le i)
    · have hlt : (Fin.rev i : ℕ) + 1 < ℓ := by simp [Fin.val_rev]; omega
      have hrev_succ : (⟨(Fin.rev i : ℕ) + 1, hlt⟩ : Fin ℓ).rev = ⟨(i : ℕ) - 1, by omega⟩ :=
        Fin.ext (by simp; omega)
      simp only [hi0, ↓reduceIte, hlt, ↓reduceDIte, za, Fin.rev_rev, hrev_succ]
      have hle1 : a ⟨(i : ℕ) - 1, by omega⟩ ≤ s := ha_le _
      have hle2 : a i ≤ a ⟨(i : ℕ) - 1, by omega⟩ := by
        have h := (admissibleAZ_iff.mp hadm).1 i; simp only [hi0, ↓reduceIte] at h; exact h
      rw [Nat.sub_sub_self hle1, show s - a i - (s - a ⟨(i : ℕ) - 1, by omega⟩) =
        a ⟨(i : ℕ) - 1, by omega⟩ - a i by omega]
      exact QAnalogue.qBinom_sub_self q hle2
  have hJz_aux := sum_pow_blockInvOn_monotone q (Finset.univ : Finset (Fin (numBetaRows r)))
    (L := betaBlockLen r) (fun _ _ _ _ h ↦ monotone_betaBlockLen r h)
    (fun p _ ↦ (betaBlockLen_bounds r p).2) z fun i ↦ by
      rw [card_ge_betaBlockLen hr i]; exact (admissibleAZ_iff.mp hadm).2 i
  have hJz : (∑ uz ∈ (Fintype.piFinset fun p ↦ Finset.range (betaBlockLen r p + 1)).filter
      (fun uz ↦ levelCountBeta uz = z), q ^ statJz r uz) =
      ∏ i : Fin ℓ, QAnalogue.qBinom q
        (r i - if h : (i : ℕ) + 1 < ℓ then z ⟨(i : ℕ) + 1, h⟩ else 0)
        (z i - if h : (i : ℕ) + 1 < ℓ then z ⟨(i : ℕ) + 1, h⟩ else 0) := by
    have hprod_eq : (∏ i : Fin ℓ, QAnalogue.qBinom q
        ((Finset.univ.filter fun p : Fin (numBetaRows r) ↦ (i : ℕ) + 1 ≤ betaBlockLen r p).card -
          if h : (i : ℕ) + 1 < ℓ then z ⟨(i : ℕ) + 1, h⟩ else 0)
        (z i - if h : (i : ℕ) + 1 < ℓ then z ⟨(i : ℕ) + 1, h⟩ else 0)) =
        ∏ i : Fin ℓ, QAnalogue.qBinom q
          (r i - if h : (i : ℕ) + 1 < ℓ then z ⟨(i : ℕ) + 1, h⟩ else 0)
          (z i - if h : (i : ℕ) + 1 < ℓ then z ⟨(i : ℕ) + 1, h⟩ else 0) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [card_ge_betaBlockLen hr i]
    rw [← hprod_eq, ← hJz_aux]
    refine Finset.sum_bij (fun uz _ ↦ uz) (fun uz huz ↦ ?_) (fun _ _ _ _ h ↦ h)
      (fun uz huz ↦ ?_) fun uz huz ↦ ?_
    · rcases Finset.mem_filter.mp huz with ⟨huzR, huzZ⟩
      exact Finset.mem_filter.mpr ⟨mem_boxFinset.mpr ⟨fun p _ ↦
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp huzR p)),
        fun p hp ↦ by simp at hp⟩, fun i ↦ by rw [← levelCountBeta_apply, huzZ]⟩
    · rcases Finset.mem_filter.mp huz with ⟨huzR, huzZ⟩
      exact ⟨uz, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun p ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le
            ((mem_boxFinset.mp huzR).1 p (Finset.mem_univ p))),
        funext fun i ↦ (levelCountBeta_apply uz i).trans (huzZ i)⟩, rfl⟩
    · have huz_le : ∀ p, uz p ≤ betaBlockLen r p := fun p ↦ Nat.lt_succ_iff.mp
        (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp huz).1 p))
      rw [statJz_eq_schillingBlockInv huz_le, SymmetricFunction.schillingBlockInv_def, blockInvOn]
      simp only [Finset.univ_product_univ]
  rw [hJa, hJz, ← Finset.prod_mul_distrib, fermionicWeightB_def]

/-- **Lemma 3.5 (pairwise level formula, `main.tex:1272–1275`)**. -/
theorem pair_inv_add_lt_eq_card_xor_levels {L₁ L₂ u₁ u₂ : ℕ} (hL : L₁ ≤ L₂) (hu₁ : u₁ ≤ L₁)
    (hu₂ : u₂ ≤ L₂) :
    SymmetricFunction.schillingPairInv L₁ L₂ u₁ u₂ + (if u₂ < u₁ then 1 else 0) =
      ((Finset.range L₁).filter fun k ↦ (k + 1 ≤ u₁ ↔ ¬ k + 1 ≤ u₂)).card := by
  rw [SymmetricFunction.schillingPairInv_def]
  by_cases hle : u₁ ≤ u₂
  · have hnot : ¬ u₂ < u₁ := not_lt.mpr hle; simp only [hle, hnot, ↓reduceIte, add_zero]
    rw [show ((Finset.range L₁).filter fun k ↦ (k + 1 ≤ u₁ ↔ ¬ k + 1 ≤ u₂)) =
        Finset.Ico u₁ (min L₁ u₂) by ext k; simp; omega, Nat.card_Ico]
  · have hlt : u₂ < u₁ := not_le.mp hle; simp only [hle, hlt, ↓reduceIte]
    rw [show ((Finset.range L₁).filter fun k ↦ (k + 1 ≤ u₁ ↔ ¬ k + 1 ≤ u₂)) =
        Finset.Ico u₂ u₁ by ext k; simp; omega, Nat.card_Ico]; omega

/-- **Lemma 3.5(a)** (`\label{lem:internal}`, `\eqref{eq:internal}`): on the adjoined $s$-block,
$\mathrm{inv}_a(T) + J_a(T) = \sum_{i = 1}^\ell a_i (s - a_i)$. -/
theorem internal_inv_add_statJa {ℓ s : ℕ} {ua : Fin s → ℕ} (hua : ∀ p, ua p ≤ ℓ) :
    SymmetricFunction.schillingInv (fun _ : Fin s ↦ ℓ) ua + statJa ℓ ua =
      ∑ i : Fin ℓ, levelCountS ℓ ua i * (s - levelCountS ℓ ua i) := by
  rw [statJa_eq_schillingBlockInv hua,
    SymmetricFunction.monotone_schillingInv_add_blockInv (fun _ _ _ ↦ le_rfl) hua (fun _ ↦ le_rfl),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [levelCountS_apply]; congr 1
  have hset : (Finset.univ.filter fun p : Fin s ↦ (i : ℕ) + 1 ≤ ℓ ∧ ¬ (i : ℕ) + 1 ≤ ua p) =
      Finset.univ \ Finset.univ.filter fun p : Fin s ↦ (i : ℕ) + 1 ≤ ua p := by
    ext p; simp [Nat.succ_le_of_lt i.isLt]
  rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

/-- **Lemma 3.5(b)** (`\label{lem:internal}`, `\eqref{eq:internal}`): on the $\beta$-block,
$\mathrm{inv}_z(T) + J_z(T) = \sum_{i = 1}^\ell z_i (r_i - z_i)$. -/
theorem internal_inv_add_statJz {ℓ : ℕ} {r : Fin ℓ → ℕ} (hr : Antitone r)
    {uz : Fin (numBetaRows r) → ℕ} (huz : ∀ p, uz p ≤ betaBlockLen r p) :
    SymmetricFunction.schillingInv (betaBlockLen r) uz + statJz r uz =
      ∑ i : Fin ℓ, levelCountBeta uz i * (r i - levelCountBeta uz i) := by
  rw [statJz_eq_schillingBlockInv huz,
    SymmetricFunction.monotone_schillingInv_add_blockInv (monotone_betaBlockLen r) huz
      (fun p ↦ (betaBlockLen_bounds r p).2),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [levelCountBeta_apply, ← card_ge_betaBlockLen hr i]; congr 1
  have hsub : (Finset.univ.filter fun p ↦ (i : ℕ) + 1 ≤ uz p) ⊆
      Finset.univ.filter fun p ↦ (i : ℕ) + 1 ≤ betaBlockLen r p :=
    fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.trans (huz p)⟩
  rw [← Finset.card_sdiff_of_subset hsub]; congr 1; ext p; simp [Finset.mem_sdiff]

/-- **Example & Figure 3 (right panel, `main.tex:1295–1338`)**. -/
theorem example_fig_multitableau_pair :
    SymmetricFunction.schillingInv ![4, 4] ![3, 1] = 1 ∧
      statJa 4 ![3, 1] = 1 ∧
      SymmetricFunction.schillingInv ![4, 4] ![3, 1] + statJa 4 ![3, 1] = 2 ∧
      ((Finset.range 4).filter fun k ↦ (k + 1 ≤ 3 ↔ ¬ k + 1 ≤ 1)) = {1, 2} := by
  have hinv : SymmetricFunction.schillingInv ![4, 4] ![3, 1] = 1 := by
    rw [SymmetricFunction.schillingInv_def, Fin.sum_univ_two]
    simp [Fin.sum_univ_two, SymmetricFunction.schillingPairInv_def]
  have hJ : statJa 4 ![3, 1] = 1 := by
    rw [statJa_eq_schillingBlockInv (by simp [Fin.forall_fin_two]),
      SymmetricFunction.schillingBlockInv_def]; decide
  exact ⟨hinv, hJ, by omega, by decide⟩

/-- **Figure 3 (left panel, `\label{fig:multitableau}`, `main.tex:1313–1325`)**. -/
theorem fig_multitableau_left_panel :
    numBetaRows ![3, 1] = 3 ∧
      List.ofFn (betaBlockLen ![3, 1]) = [1, 1, 2] ∧
      levelCountS 2 ![2, 1] = ![2, 1] ∧
      levelCountBeta (betaBlockLen ![3, 1]) = ![3, 1] ∧
      AdmissibleAZ ![3, 1] 2 ![2, 1] ![3, 1] := by
  have hnb : numBetaRows ![3, 1] = 3 := by rw [numBetaRows_def]; decide
  have hbeta (p : Fin (numBetaRows ![3, 1])) : betaBlockLen ![3, 1] p =
      (Finset.univ.filter fun i : Fin 2 ↦ (3 - 1 - p.1) + 1 ≤ ![3, 1] i).card := by
    rw [betaBlockLen_def, Fin.val_rev, show numBetaRows ![3, 1] - (p.1 + 1) = 3 - 1 - p.1 by omega]
  have hlist : List.ofFn (betaBlockLen ![3, 1]) = [1, 1, 2] := by
    refine List.ext_getElem (by rw [List.length_ofFn, hnb]; rfl) fun k hk1 hk2 ↦ ?_
    simp only [List.length_cons, List.length_nil] at hk2
    simp only [List.getElem_ofFn, hbeta]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide
  have hcard (m : ℕ) :
      (Finset.univ.filter fun p : Fin (numBetaRows ![3, 1]) ↦
        m ≤ betaBlockLen ![3, 1] p).card =
      (Finset.univ.filter fun p : Fin 3 ↦
        m ≤ (Finset.univ.filter fun i : Fin 2 ↦ (3 - 1 - p.1) + 1 ≤ ![3, 1] i).card).card :=
    Finset.card_bij (fun p _ ↦ Fin.cast hnb p)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h2 := (Finset.mem_filter.mp hp).2; rwa [hbeta] at h2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      fun q hq ↦ ⟨Fin.cast hnb.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h2 := (Finset.mem_filter.mp hq).2; rw [hbeta]; exact h2⟩, by ext; rfl⟩
  refine ⟨hnb, hlist,
    by ext i; fin_cases i <;> (rw [levelCountS_apply]; decide),
    by ext i; fin_cases i <;> (rw [levelCountBeta_apply, hcard]; decide),
    by simp [admissibleAZ_iff, Fin.forall_fin_two]⟩

end Papers.arxiv_2608_05480
