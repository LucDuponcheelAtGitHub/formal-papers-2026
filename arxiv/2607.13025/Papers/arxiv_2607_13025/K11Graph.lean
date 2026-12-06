module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken-ichi Kawarabayashi, Hirotaka Yoneda,
   Masataka Yoneda, "The Balanced Four-Color Theorem", arXiv:2607.13025 (v1),
   https://arxiv.org/abs/2607.13025. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Set.Card

/-!
# The Tightness Graph $K_{1,1,n-2}$ (`k11Graph`)

Defines the complete tripartite graph $K_{1,1,m}$ on `Fin 2 ⊕ Fin m` ($n = m + 2$, Figure 1 of
`arXiv:2607.13025v1`) and proves its vertex count (`natCard_k11Graph_vertex`), basic $3$- and
$4$-colorability, and color-class cardinality identities.
-/

public section

namespace Papers.arxiv_2607_13025

open SimpleGraph

/-- The complete tripartite graph $K_{1,1,m}$ on `Fin 2 ⊕ Fin m` ($n = m + 2$, Figure 1). -/
def k11Graph (m : ℕ) : SimpleGraph (Fin 2 ⊕ Fin m) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inr _, Sum.inr _ => False
    | _, _ => True
  symm := ⟨by rintro (_ | _) (_ | _) <;> simp [ne_comm]⟩
  loopless := ⟨by rintro (_ | _) <;> simp⟩

/-- Definitional expansion of `k11Graph`. -/
theorem k11Graph_def (m : ℕ) :
    k11Graph m =
      { Adj := fun u v : Fin 2 ⊕ Fin m ↦
          match u, v with
          | Sum.inl i, Sum.inl j => i ≠ j
          | Sum.inr _, Sum.inr _ => False
          | _, _ => True
        symm := ⟨by rintro (_ | _) (_ | _) <;> simp [ne_comm]⟩
        loopless := ⟨by rintro (_ | _) <;> simp⟩ } := by
  unfold k11Graph; rfl

@[simp, grind =] theorem k11Graph_adj_inl_inl {m : ℕ} (i j : Fin 2) :
    (k11Graph m).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j := by
  unfold k11Graph; rfl

@[simp] theorem k11Graph_adj_inl_inr {m : ℕ} (i : Fin 2) (j : Fin m) :
    (k11Graph m).Adj (Sum.inl i) (Sum.inr j) := by
  unfold k11Graph; trivial

@[simp] theorem k11Graph_adj_inr_inl {m : ℕ} (j : Fin m) (i : Fin 2) :
    (k11Graph m).Adj (Sum.inr j) (Sum.inl i) := by
  unfold k11Graph; trivial

@[simp] theorem not_k11Graph_adj_inr_inr {m : ℕ} (j₁ j₂ : Fin m) :
    ¬ (k11Graph m).Adj (Sum.inr j₁) (Sum.inr j₂) := by
  unfold k11Graph; exact id

/-- The number of vertices of `k11Graph m` is `m + 2`. -/
theorem natCard_k11Graph_vertex (m : ℕ) : Nat.card (Fin 2 ⊕ Fin m) = m + 2 := by
  rw [Nat.card_sum, Nat.card_fin, Nat.card_fin, Nat.add_comm]

private lemma sum_ncard_colorClass_k11 {m k : ℕ} (φ : (k11Graph m).Coloring (Fin k)) :
    ∑ c : Fin k, (φ.colorClass c).ncard = m + 2 := by
  classical
  have hcard : ∀ c : Fin k,
      (φ.colorClass c).ncard = (Finset.univ.filter (fun v : Fin 2 ⊕ Fin m ↦ φ v = c)).card :=
    fun c ↦ by
      rw [Set.ncard_eq_toFinset_card' (φ.colorClass c)]
      congr 1; ext v; simp only [Set.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
  simp_rw [hcard]
  have htot := (Finset.card_eq_sum_card_fiberwise (f := fun v : Fin 2 ⊕ Fin m ↦ φ v)
    (s := (Finset.univ : Finset (Fin 2 ⊕ Fin m))) (t := (Finset.univ : Finset (Fin k)))
    (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [htot, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_comm]

/-- `k11Graph m` ($K_{1,1,m}$) is $3$-colorable. -/
theorem colorable_three_k11Graph (m : ℕ) : (k11Graph m).Colorable 3 := by
  refine ⟨Coloring.mk
    (fun v : Fin 2 ⊕ Fin m ↦ match v with | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr _ => 2) ?_⟩
  rintro (i | j) (i' | j') hadj
  · rw [k11Graph_adj_inl_inl] at hadj; fin_cases i <;> fin_cases i' <;> simp_all
  · fin_cases i <;> simp
  · fin_cases i' <;> simp
  · exact (not_k11Graph_adj_inr_inr j j' hadj).elim

/-- `k11Graph m` ($K_{1,1,m}$) is $4$-colorable. -/
theorem colorable_four_k11Graph (m : ℕ) : (k11Graph m).Colorable 4 :=
  (colorable_three_k11Graph m).mono (by decide)

/-- Every vertex `Sum.inl i` of `k11Graph m` is universal, so its color class is `{Sum.inl i}`. -/
theorem colorClass_k11Graph_inl {m : ℕ} {C : Type*} (φ : (k11Graph m).Coloring C) (i : Fin 2) :
    φ.colorClass (φ (Sum.inl i)) = {Sum.inl i} := by
  ext v; simp only [Set.mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases v with i' | j
  · by_contra hne
    exact φ.valid (k11Graph_adj_inl_inl i' i |>.mpr fun h ↦ hne (congrArg Sum.inl h)) hv
  · exact (φ.valid (k11Graph_adj_inr_inl j i) hv).elim

/-- In any proper coloring of `k11Graph m`, the color of `Sum.inl i` has size `1`. -/
@[simp, grind =] theorem ncard_colorClass_k11Graph_inl {m : ℕ} {C : Type*}
    (φ : (k11Graph m).Coloring C) (i : Fin 2) : (φ.colorClass (φ (Sum.inl i))).ncard = 1 := by
  rw [colorClass_k11Graph_inl φ i, Set.ncard_singleton]

/-- Summing color-class sizes of `k11Graph m` outside `φ (Sum.inl 0)` and `φ (Sum.inl 1)` gives
$m = n - 2$. -/
theorem sum_ncard_colorClass_erase_inl_k11Graph {m k : ℕ} (φ : (k11Graph m).Coloring (Fin k)) :
    (∑ c ∈ (Finset.univ.erase (φ (Sum.inl 0))).erase (φ (Sum.inl 1)),
      (φ.colorClass c).ncard) = m := by
  have hne : φ (Sum.inl 1) ≠ φ (Sum.inl 0) :=
    φ.valid (k11Graph_adj_inl_inl 1 0 |>.mpr (by decide))
  have hsum := sum_ncard_colorClass_k11 φ
  have h1 := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin k)))
    (f := fun c : Fin k ↦ (φ.colorClass c).ncard) (Finset.mem_univ (φ (Sum.inl 0)))
  have h2 := Finset.sum_erase_add (s := Finset.univ.erase (φ (Sum.inl 0)))
    (f := fun c : Fin k ↦ (φ.colorClass c).ncard) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
  rw [ncard_colorClass_k11Graph_inl φ 0] at h1; rw [ncard_colorClass_k11Graph_inl φ 1] at h2; omega

end Papers.arxiv_2607_13025

end
