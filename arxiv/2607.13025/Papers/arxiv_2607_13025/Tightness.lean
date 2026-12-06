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

public import PaperLib.Combinatorics.SimpleGraph.EquitableColoring
public import Papers.arxiv_2607_13025.K11Graph

/-!
# Equitable $4$-Coloring Impossibility and Sharpness on $K_{1,1,n-2}$

Formalizes Section 1.2 (line 87) of Ken-ichi Kawarabayashi, Hirotaka Yoneda, and Masataka Yoneda,
*The Balanced Four-Color Theorem* (`arXiv:2607.13025v1`): $K_{1,1,n-2}$ admits no equitable
$4$-coloring for $n \ge 7$ ($m \ge 5$) and is equitably $4$-colorable at $n = 6$ ($m = 4$),
stated on the canonical `PaperLib` predicates `SimpleGraph.Coloring.IsEquitable` and
`SimpleGraph.EquitablyColorable`.
-/

public section

namespace Papers.arxiv_2607_13025

open SimpleGraph

/-- For $m \ge 5$ ($n \ge 7$), no $4$-coloring of `k11Graph m` is equitable. -/
theorem not_isEquitable_four_k11Graph {m : ℕ} (hm : 5 ≤ m) (φ : (k11Graph m).Coloring (Fin 4)) :
    ¬ φ.IsEquitable := by
  intro heq; rw [Coloring.isEquitable_iff_ncard] at heq
  let c₀ := φ (Sum.inl 0); let c₁ := φ (Sum.inl 1)
  have hne : c₁ ≠ c₀ := φ.valid (k11Graph_adj_inl_inl 1 0 |>.mpr (by decide))
  let R : Finset (Fin 4) := (Finset.univ.erase c₀).erase c₁
  have hR_card : R.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_fin]
  have hsum_le : m ≤ 4 := by
    rw [← sum_ncard_colorClass_erase_inl_k11Graph φ]
    calc (∑ c ∈ R, (φ.colorClass c).ncard) ≤ ∑ _c ∈ R, 2 := Finset.sum_le_sum fun c _ ↦ by
            have h := heq c c₀
            have hc : {v | φ v = c} = φ.colorClass c := rfl
            have hc₀ : {v | φ v = c₀} = φ.colorClass c₀ := rfl
            rw [hc, hc₀, ncard_colorClass_k11Graph_inl φ 0] at h
            exact h
      _ = 4 := by rw [Finset.sum_const, smul_eq_mul, hR_card]
  omega

/-- For $m \ge 5$ ($n \ge 7$), `k11Graph m` is not equitably $4$-colorable. -/
theorem not_equitablyColorable_four_k11Graph {m : ℕ} (hm : 5 ≤ m) :
    ¬ (k11Graph m).EquitablyColorable 4 := fun ⟨φ, hφ⟩ ↦ not_isEquitable_four_k11Graph hm φ hφ

/-- Sharpness at $m = 4$ ($n = 6$): `k11Graph 4` is equitably $4$-colorable. -/
theorem equitablyColorable_four_k11Graph_four : (k11Graph 4).EquitablyColorable 4 := by
  let φ : (k11Graph 4).Coloring (Fin 4) := Coloring.mk
    (fun v : Fin 2 ⊕ Fin 4 ↦
      match v with | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr j => if j.val < 2 then 2 else 3)
    fun {u v} hadj ↦ by
      rcases u with i | j <;> rcases v with i' | j'
      · rw [k11Graph_adj_inl_inl] at hadj; fin_cases i <;> fin_cases i' <;> simp_all
      · fin_cases i <;> fin_cases j' <;> simp
      · fin_cases j <;> fin_cases i' <;> simp
      · exact (not_k11Graph_adj_inr_inr j j' hadj).elim
  have hφ : ∀ v : Fin 2 ⊕ Fin 4, φ v =
      match v with | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr j => if j.val < 2 then 2 else 3 :=
    fun _ ↦ rfl
  refine ⟨φ, Coloring.isEquitable_iff_ncard.mpr fun i j ↦ ?_⟩
  have h1 : ∀ c : Fin 4, 1 ≤ {v : Fin 2 ⊕ Fin 4 | φ v = c}.ncard := fun c ↦ by
    have hne : {v : Fin 2 ⊕ Fin 4 | φ v = c}.Nonempty := by
      fin_cases c
      · exact ⟨Sum.inl 0, rfl⟩
      · exact ⟨Sum.inl 1, rfl⟩
      · exact ⟨Sum.inr 0, rfl⟩
      · exact ⟨Sum.inr 2, rfl⟩
    exact (Set.ncard_pos (hs := Set.toFinite _)).mpr hne
  have h2 : ∀ c : Fin 4, {v : Fin 2 ⊕ Fin 4 | φ v = c}.ncard ≤ 2 := fun c ↦ by
    have hsub : {v : Fin 2 ⊕ Fin 4 | φ v = c} ⊆
        match c with
        | 0 => {Sum.inl 0}
        | 1 => {Sum.inl 1}
        | 2 => {Sum.inr 0, Sum.inr 1}
        | 3 => {Sum.inr 2, Sum.inr 3} := by
      intro v hv
      change φ v = c at hv
      rw [hφ] at hv
      rcases v with a | b
      · fin_cases a <;> fin_cases c <;> simp at hv ⊢
      · fin_cases b <;> fin_cases c <;> simp at hv ⊢
    have hle := Set.ncard_le_ncard hsub
    fin_cases c
    · exact le_trans hle (by rw [Set.ncard_singleton]; omega)
    · exact le_trans hle (by rw [Set.ncard_singleton]; omega)
    · exact le_trans hle (le_trans (Set.ncard_insert_le _ _) (by rw [Set.ncard_singleton]))
    · exact le_trans hle (le_trans (Set.ncard_insert_le _ _) (by rw [Set.ncard_singleton]))
  have := h1 j; have := h2 i; omega

end Papers.arxiv_2607_13025

end
