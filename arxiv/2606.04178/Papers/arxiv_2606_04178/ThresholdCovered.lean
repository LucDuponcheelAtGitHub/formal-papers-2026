module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Guillaume and Tyriana Williams, "A
   Structural Approach to Burning Number", arXiv:2606.04178 (v3), https://arxiv.org/abs/2606.04178.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04178.MaxDegreeTwo
public import Papers.arxiv_2606_04178.Preliminaries
public import Papers.arxiv_2606_04178.SplitBurning

/-!
# Burning Number and Structure of `{K₂ + 2K₁, P₄, C₄}`-Free Graphs

Formalizes Section 3.3 (and the sequential-cone remark in Section 2) of Jean Guillaume and Tyriana
Williams, *A Structural Approach to Burning Number* (`arXiv:2606.04178v3`), establishing the
complete structural classification of disconnected `{K₂ + 2K₁, P₄, C₄}`-free (threshold-covered)
graphs, the sharp repaired Theorem 3.5, and the compiling counterexamples documented in
`README.md#formalization-notes`.

## Main declarations

- **Connected `{K₂ + 2K₁, P₄, C₄}`-free graphs**:
  `Papers.arxiv_2606_04178.IsThresholdCovered.exists_isUniversal`,
  `Papers.arxiv_2606_04178.IsThresholdCovered.burningNumber_eq_two`,
  `Papers.arxiv_2606_04178.IsThresholdCovered.isWellBurnable`
- **Canonical disconnected `{K₂ + 2K₁, P₄, C₄}`-free families**:
  `Papers.arxiv_2606_04178.isThresholdCovered_top_sum_top`,
  `Papers.arxiv_2606_04178.isThresholdCovered_sum_bot_unit_iff`,
  `Papers.arxiv_2606_04178.burningNumber_sum_bot_unit_of_isUniversal`,
  `Papers.arxiv_2606_04178.burningNumber_top_sum_top`,
  `Papers.arxiv_2606_04178.burningNumber_twoK2Graph`
- **Complete structural classification & sharp repaired Theorem 3.5**:
  `Papers.arxiv_2606_04178.IsThresholdCovered.disconnected_structure`,
  `Papers.arxiv_2606_04178.IsThresholdCovered.burningNumber_le_three`,
  `Papers.arxiv_2606_04178.IsThresholdCovered.burningNumber_eq_three_iff`,
  `Papers.arxiv_2606_04178.IsThresholdCovered.nonempty_iso_twoK2Graph_of_card_four`,
  `Papers.arxiv_2606_04178.IsThresholdCovered.burningNumber_cases`
- **Compiling counterexamples and refutations for `README.md#formalization-notes`**:
  `Papers.arxiv_2606_04178.emptyGraph_four_thresholdCovered_burningNumber_four`,
  `Papers.arxiv_2606_04178.not_forall_isThresholdCovered_burningNumber_le_three`,
  `Papers.arxiv_2606_04178.isThresholdCovered_diamondGraph`,
  `Papers.arxiv_2606_04178.diamondGraph_isThresholdCovered_and_isSplit`,
  `Papers.arxiv_2606_04178.diamond_sum_bot_thresholdCovered_burningNumber_two`,
  `Papers.arxiv_2606_04178.two_k3_thresholdCovered_burningNumber_three_not_iso_twoK2`,
  `Papers.arxiv_2606_04178.not_forall_isThresholdCovered_burningNumber_eq_three_iso_twoK2`,
  `Papers.arxiv_2606_04178.exists_isUniversal_coneGraph`,
  `Papers.arxiv_2606_04178.not_all_isThresholdCovered_from_twoK2_cones`

## Source correspondence

- Section 2 (sequential construction note at line 201 and split remark at lines 251, 477,
  `arXiv:2606.04178v3`): `Papers.arxiv_2606_04178.IsThresholdCovered.coneGraph` (`Preliminaries`),
  `Papers.arxiv_2606_04178.diamondGraph_isThresholdCovered_and_isSplit`,
  `Papers.arxiv_2606_04178.exists_isUniversal_coneGraph`,
  `Papers.arxiv_2606_04178.not_all_isThresholdCovered_from_twoK2_cones`,
  `Papers.arxiv_2606_04178.two_k3_thresholdCovered_burningNumber_three_not_iso_twoK2`.
- Section 3.3, Theorem 3.5 & post-proof well-burnability corollary (`arXiv:2606.04178v3`,
  lines 318–329):
  `Papers.arxiv_2606_04178.IsThresholdCovered.burningNumber_eq_two`,
  `Papers.arxiv_2606_04178.IsThresholdCovered.isWellBurnable`,
  `Papers.arxiv_2606_04178.IsThresholdCovered.disconnected_structure`,
  `Papers.arxiv_2606_04178.IsThresholdCovered.burningNumber_le_three`,
  `Papers.arxiv_2606_04178.IsThresholdCovered.burningNumber_eq_three_iff`,
  `Papers.arxiv_2606_04178.IsThresholdCovered.nonempty_iso_twoK2Graph_of_card_four`,
  `Papers.arxiv_2606_04178.IsThresholdCovered.burningNumber_cases`,
  `Papers.arxiv_2606_04178.not_forall_isThresholdCovered_burningNumber_le_three`,
  `Papers.arxiv_2606_04178.not_forall_isThresholdCovered_burningNumber_eq_three_iso_twoK2`.

## Formalization Notes

See `README.md#formalization-notes`:
1. Theorem 3.5 (`arXiv:2606.04178v3`, lines 320–326): disconnected `{K₂ + 2K₁, P₄, C₄}`-free graphs
   are not restricted to `2K₂`. Specifically, `emptyGraph (Fin 4)` ($\overline{K}_4$) is
   `{K₂ + 2K₁, P₄, C₄}`-free with `burningNumber = 4 > 3`
   (`not_forall_isThresholdCovered_burningNumber_le_three`); `diamondGraph ⊕g ⊥` is a disconnected
   edge-bearing `{K₂ + 2K₁, P₄, C₄}`-free graph with `burningNumber = 2`; and
   `(⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))` ($2K_3$) is a disconnected
   `{K₂ + 2K₁, P₄, C₄}`-free graph on `6` vertices (not isomorphic to `2K₂`) with
   `burningNumber = 3` (`not_forall_isThresholdCovered_burningNumber_eq_three_iso_twoK2`). Theorem
   `IsThresholdCovered.disconnected_structure` classifies all disconnected
   `{K₂ + 2K₁, P₄, C₄}`-free graphs into three exact families (`⊥`, `H ⊕g K₁` where `H` is
   connected `{K₂ + K₁, P₄, C₄}`-free, and `K_r ⊕g K_s` for `r, s ≥ 2`), proving that every
   non-edgeless member has `burningNumber ≤ 3` and that `burningNumber = 3` (for `G ≠ ⊥`) holds if
   and only if `G ≃g K_r ⊕g K_s` (`r, s ≥ 2`), with `2K₂` as the unique `4`-vertex case.
2. Section 2, line 201 (`arXiv:2606.04178v3`): `2K₃` is `{K₂ + 2K₁, P₄, C₄}`-free and non-split, yet
   has `6` vertices and zero universal vertices, so it cannot be constructed sequentially from
   `2K₂` by adding dominating vertices (`not_all_isThresholdCovered_from_twoK2_cones`).
3. Section 2 & Conclusion, lines 251, 477 (`arXiv:2606.04178v3`): not every
   `{K₂ + 2K₁, P₄, C₄}`-free graph is non-split (`diamondGraph_isThresholdCovered_and_isSplit`).
-/

@[expose] public section

namespace Papers.arxiv_2606_04178

open SimpleGraph

/-! ### Connected `{K₂ + 2K₁, P₄, C₄}`-Free Graphs -/

section ConnectedThresholdCovered

variable {V : Type*}

/-- Every finite connected `{K₂ + 2K₁, P₄, C₄}`-free graph admits a universal (dominating) vertex.
-/
theorem IsThresholdCovered.exists_isUniversal [Finite V] {G : SimpleGraph V}
    (hG : IsThresholdCovered G) (hconn : G.Connected) : ∃ v : V, G.IsUniversal v :=
  exists_isUniversal_of_connected_isEmpty_p4_c4 hconn hG.2.2 hG.2.1

/-- On any nontrivial finite connected `{K₂ + 2K₁, P₄, C₄}`-free graph `G`, `G.burningNumber = 2`
(via the existence of a universal vertex). -/
theorem IsThresholdCovered.burningNumber_eq_two [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : IsThresholdCovered G) (hconn : G.Connected) : G.burningNumber = 2 :=
  (hG.exists_isUniversal hconn).choose_spec.burningNumber_eq_two

/-- Every connected finite `{K₂ + 2K₁, P₄, C₄}`-free graph is well-burnable. -/
theorem IsThresholdCovered.isWellBurnable [Fintype V] {G : SimpleGraph V}
    (hG : IsThresholdCovered G) (hconn : G.Connected) : G.IsWellBurnable :=
  Connected.isWellBurnable_of_isEmpty_p4_c4 hconn hG.2.2 hG.2.1

end ConnectedThresholdCovered

/-! ### Canonical Disconnected `{K₂ + 2K₁, P₄, C₄}`-Free Families -/

section CanonicalFamilies

/-- Every disjoint union `(⊤ : SimpleGraph A) ⊕g (⊤ : SimpleGraph B)` of two complete graphs is
`{K₂ + 2K₁, C₄, P₄}`-free. -/
theorem isThresholdCovered_top_sum_top (A B : Type*) :
    IsThresholdCovered ((⊤ : SimpleGraph A) ⊕g (⊤ : SimpleGraph B)) := by
  refine ⟨⟨fun f ↦ ?_⟩, ⟨fun f ↦ ?_⟩, ⟨fun f ↦ ?_⟩⟩
  · have h01 := f.map_adj_iff.mpr (by decide : k2PlusTwoK1Graph.Adj (.inl 0) (.inl 1))
    have hn02 := mt f.map_adj_iff.mp (by decide : ¬ k2PlusTwoK1Graph.Adj (.inl 0) (.inr 0))
    have hn03 := mt f.map_adj_iff.mp (by decide : ¬ k2PlusTwoK1Graph.Adj (.inl 0) (.inr 1))
    have hn23 := mt f.map_adj_iff.mp (by decide : ¬ k2PlusTwoK1Graph.Adj (.inr 0) (.inr 1))
    have hne02 : f (.inl 0) ≠ f (.inr 0) := f.injective.ne (by decide)
    have hne03 : f (.inl 0) ≠ f (.inr 1) := f.injective.ne (by decide)
    have hne23 : f (.inr 0) ≠ f (.inr 1) := f.injective.ne (by decide)
    rcases hx0 : f (.inl 0) with a₀ | b₀ <;> rcases hx1 : f (.inl 1) with a₁ | b₁
    · rcases hx2 : f (.inr 0) with a₂ | b₂
      · rw [hx0, hx2] at hn02 hne02
        exact hn02 (sum_adj_inl.mpr (Sum.inl_injective.ne_iff.mp hne02))
      · rcases hx3 : f (.inr 1) with a₃ | b₃
        · rw [hx0, hx3] at hn03 hne03
          exact hn03 (sum_adj_inl.mpr (Sum.inl_injective.ne_iff.mp hne03))
        · rw [hx2, hx3] at hn23 hne23
          exact hn23 (sum_adj_inr.mpr (Sum.inr_injective.ne_iff.mp hne23))
    · rw [hx0, hx1] at h01; exact not_adj_sum_inl_inr _ _ h01
    · rw [hx0, hx1] at h01; exact not_adj_sum_inl_inr _ _ h01.symm
    · rcases hx2 : f (.inr 0) with a₂ | b₂
      · rcases hx3 : f (.inr 1) with a₃ | b₃
        · rw [hx2, hx3] at hn23 hne23
          exact hn23 (sum_adj_inl.mpr (Sum.inl_injective.ne_iff.mp hne23))
        · rw [hx0, hx3] at hn03 hne03
          exact hn03 (sum_adj_inr.mpr (Sum.inr_injective.ne_iff.mp hne03))
      · rw [hx0, hx2] at hn02 hne02
        exact hn02 (sum_adj_inr.mpr (Sum.inr_injective.ne_iff.mp hne02))
  · have h01 := f.map_adj_iff.mpr (by decide : (cycleGraph 4).Adj 0 1)
    have h12 := f.map_adj_iff.mpr (by decide : (cycleGraph 4).Adj 1 2)
    have hn02 := mt f.map_adj_iff.mp (by decide : ¬ (cycleGraph 4).Adj 0 2)
    have hne02 : f 0 ≠ f 2 := f.injective.ne (by decide)
    rcases hx1 : f 1 with a₁ | b₁ <;> rcases hx0 : f 0 with a₀ | b₀ <;>
      rcases hx2 : f 2 with a₂ | b₂
    · rw [hx0, hx2] at hn02 hne02
      exact hn02 (sum_adj_inl.mpr (Sum.inl_injective.ne_iff.mp hne02))
    · rw [hx1, hx2] at h12; exact not_adj_sum_inl_inr _ _ h12
    · rw [hx0, hx1] at h01; exact not_adj_sum_inl_inr _ _ h01.symm
    · rw [hx0, hx1] at h01; exact not_adj_sum_inl_inr _ _ h01.symm
    · rw [hx0, hx1] at h01; exact not_adj_sum_inl_inr _ _ h01
    · rw [hx0, hx1] at h01; exact not_adj_sum_inl_inr _ _ h01
    · rw [hx1, hx2] at h12; exact not_adj_sum_inl_inr _ _ h12.symm
    · rw [hx0, hx2] at hn02 hne02
      exact hn02 (sum_adj_inr.mpr (Sum.inr_injective.ne_iff.mp hne02))
  · have h01 := f.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 0 1)
    have h12 := f.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 1 2)
    have hn02 := mt f.map_adj_iff.mp (by decide : ¬ (pathGraph 4).Adj 0 2)
    have hne02 : f 0 ≠ f 2 := f.injective.ne (by decide)
    rcases hx1 : f 1 with a₁ | b₁ <;> rcases hx0 : f 0 with a₀ | b₀ <;>
      rcases hx2 : f 2 with a₂ | b₂
    · rw [hx0, hx2] at hn02 hne02
      exact hn02 (sum_adj_inl.mpr (Sum.inl_injective.ne_iff.mp hne02))
    · rw [hx1, hx2] at h12; exact not_adj_sum_inl_inr _ _ h12
    · rw [hx0, hx1] at h01; exact not_adj_sum_inl_inr _ _ h01.symm
    · rw [hx0, hx1] at h01; exact not_adj_sum_inl_inr _ _ h01.symm
    · rw [hx0, hx1] at h01; exact not_adj_sum_inl_inr _ _ h01
    · rw [hx0, hx1] at h01; exact not_adj_sum_inl_inr _ _ h01
    · rw [hx1, hx2] at h12; exact not_adj_sum_inl_inr _ _ h12.symm
    · rw [hx0, hx2] at hn02 hne02
      exact hn02 (sum_adj_inr.mpr (Sum.inr_injective.ne_iff.mp hne02))

/-- Adding a single isolated vertex (`H ⊕g (⊥ : SimpleGraph Unit)`) gives a threshold-covered graph
if and only if `H` is threshold covered and `K₂ + K₁`-free (every edge of `H` meets every remaining
vertex of `H`). -/
theorem isThresholdCovered_sum_bot_unit_iff {W : Type*} {H : SimpleGraph W} :
    IsThresholdCovered (H ⊕g (⊥ : SimpleGraph Unit)) ↔
      IsThresholdCovered H ∧ ∀ a b c : W, H.Adj a b → c ≠ a → c ≠ b → H.Adj a c ∨ H.Adj b c := by
  constructor
  · intro hsum
    refine ⟨Embedding.isThresholdCovered Embedding.sumInl hsum, fun a b c hab hca hcb ↦ ?_⟩
    by_contra! hneither
    let fn : Fin 2 ⊕ Fin 2 → W ⊕ Unit
      | .inl 0 => .inl a | .inl 1 => .inl b | .inr 0 => .inl c | .inr 1 => .inr ()
    refine hsum.1.false
      { toFun := fn
        inj' := by
          have hab_ne : a ≠ b := hab.ne
          have hba_ne : b ≠ a := hab.ne.symm
          have hac_ne : a ≠ c := hca.symm
          have hbc_ne : b ≠ c := hcb.symm
          rintro (u | u) (v | v) heq <;> fin_cases u <;> fin_cases v <;> dsimp [fn] at heq <;>
            first
              | rfl
              | exact absurd heq Sum.inl_ne_inr
              | exact absurd heq Sum.inr_ne_inl
              | exact absurd (Sum.inl_injective heq) (by assumption)
        map_rel_iff' := fun {x y} ↦ by
          change (H ⊕g (⊥ : SimpleGraph Unit)).Adj (fn x) (fn y) ↔ k2PlusTwoK1Graph.Adj x y
          have hba := hab.symm
          have hna_c : ¬ H.Adj a c := hneither.1
          have hnc_a : ¬ H.Adj c a := fun h ↦ hneither.1 h.symm
          have hnb_c : ¬ H.Adj b c := hneither.2
          have hnc_b : ¬ H.Adj c b := fun h ↦ hneither.2 h.symm
          have haa := H.loopless.irrefl a; have hbb := H.loopless.irrefl b
          have hcc := H.loopless.irrefl c
          have hno1 : ¬ (H ⊕g (⊥ : SimpleGraph Unit)).Adj (.inl a) (.inr ()) :=
            not_adj_sum_inl_inr _ _
          have hno2 : ¬ (H ⊕g (⊥ : SimpleGraph Unit)).Adj (.inl b) (.inr ()) :=
            not_adj_sum_inl_inr _ _
          have hno3 : ¬ (H ⊕g (⊥ : SimpleGraph Unit)).Adj (.inl c) (.inr ()) :=
            not_adj_sum_inl_inr _ _
          have hno4 : ¬ (H ⊕g (⊥ : SimpleGraph Unit)).Adj (.inr ()) (.inl a) :=
            fun h ↦ not_adj_sum_inl_inr _ _ h.symm
          have hno5 : ¬ (H ⊕g (⊥ : SimpleGraph Unit)).Adj (.inr ()) (.inl b) :=
            fun h ↦ not_adj_sum_inl_inr _ _ h.symm
          have hno6 : ¬ (H ⊕g (⊥ : SimpleGraph Unit)).Adj (.inr ()) (.inl c) :=
            fun h ↦ not_adj_sum_inl_inr _ _ h.symm
          have hno7 : ¬ (H ⊕g (⊥ : SimpleGraph Unit)).Adj (.inr ()) (.inr ()) :=
            (H ⊕g (⊥ : SimpleGraph Unit)).loopless.irrefl _
          have hadj_ab : (H ⊕g (⊥ : SimpleGraph Unit)).Adj (.inl a) (.inl b) :=
            sum_adj_inl.mpr hab
          have hadj_ba : (H ⊕g (⊥ : SimpleGraph Unit)).Adj (.inl b) (.inl a) :=
            sum_adj_inl.mpr hba
          have hn_aa : ¬ (H ⊕g (⊥ : SimpleGraph Unit)).Adj (.inl a) (.inl a) :=
            fun h ↦ haa (sum_adj_inl.mp h)
          have hn_bb : ¬ (H ⊕g (⊥ : SimpleGraph Unit)).Adj (.inl b) (.inl b) :=
            fun h ↦ hbb (sum_adj_inl.mp h)
          have hn_cc : ¬ (H ⊕g (⊥ : SimpleGraph Unit)).Adj (.inl c) (.inl c) :=
            fun h ↦ hcc (sum_adj_inl.mp h)
          have hn_ac : ¬ (H ⊕g (⊥ : SimpleGraph Unit)).Adj (.inl a) (.inl c) :=
            fun h ↦ hna_c (sum_adj_inl.mp h)
          have hn_ca : ¬ (H ⊕g (⊥ : SimpleGraph Unit)).Adj (.inl c) (.inl a) :=
            fun h ↦ hnc_a (sum_adj_inl.mp h)
          have hn_bc : ¬ (H ⊕g (⊥ : SimpleGraph Unit)).Adj (.inl b) (.inl c) :=
            fun h ↦ hnb_c (sum_adj_inl.mp h)
          have hn_cb : ¬ (H ⊕g (⊥ : SimpleGraph Unit)).Adj (.inl c) (.inl b) :=
            fun h ↦ hnc_b (sum_adj_inl.mp h)
          rcases x with u | u <;> rcases y with v | v <;> fin_cases u <;> fin_cases v <;>
            dsimp [fn] <;>
            first
              | exact iff_of_true (by assumption) (by decide)
              | exact iff_of_false (by assumption) (by decide) }
  · rintro ⟨hH, hno_k2k1⟩
    have liftNoIso {P : SimpleGraph (Fin 4)} (hnoIso : ∀ i : Fin 4, ∃ j : Fin 4, P.Adj i j)
        (hP : IsEmpty (P ↪g H)) : IsEmpty (P ↪g H ⊕g (⊥ : SimpleGraph Unit)) := by
      refine ⟨fun f ↦ ?_⟩
      have hleft : ∀ i : Fin 4, ∃ w : W, f i = .inl w := fun i ↦ by
        obtain ⟨j, hij⟩ := hnoIso i
        have hadj := f.map_adj_iff.mpr hij
        rcases hx : f i with w | ⟨⟩ <;> rcases hy : f j with w' | ⟨⟩
        · exact ⟨w, rfl⟩
        · exact ⟨w, rfl⟩
        · rw [hx, hy] at hadj; exact (not_adj_sum_inl_inr _ _ hadj.symm).elim
        · rw [hx, hy] at hadj; exact False.elim (sum_adj_inr.mp hadj)
      choose g hg using hleft
      refine hP.false
        { toFun := g
          inj' := fun i j heq ↦ f.injective (by rw [hg i, hg j, heq])
          map_rel_iff' := fun {i j} ↦ by
            change H.Adj (g i) (g j) ↔ P.Adj i j
            rw [← f.map_adj_iff, hg i, hg j, sum_adj_inl] }
    refine ⟨⟨fun f ↦ ?_⟩, ?_, ?_⟩
    · have h01 := f.map_adj_iff.mpr (by decide : k2PlusTwoK1Graph.Adj (.inl 0) (.inl 1))
      rcases hx0 : f (.inl 0) with a | ⟨⟩ <;> rcases hx1 : f (.inl 1) with b | ⟨⟩
      · have hab : H.Adj a b := sum_adj_inl.mp (hx0 ▸ hx1 ▸ h01)
        -- At least one of `f (.inr 0)`, `f (.inr 1)` must be `.inl c` because `Unit` has 1 element!
        rcases hx2 : f (.inr 0) with c | ⟨⟩
        · rcases hx3 : f (.inr 1) with d | ⟨⟩
          · -- All four lie in `H`! Pull back `f` to `H`!
            let toW : Fin 2 ⊕ Fin 2 → W
              | .inl 0 => a | .inl 1 => b | .inr 0 => c | .inr 1 => d
            have htoW : ∀ z : Fin 2 ⊕ Fin 2, f z = .inl (toW z) := by
              rintro (u | u) <;> fin_cases u <;> simp [toW, hx0, hx1, hx2, hx3]
            exact hH.1.false
              { toFun := toW
                inj' := fun x y heq ↦ f.injective (by rw [htoW x, htoW y, heq])
                map_rel_iff' := fun {x y} ↦ by
                  change H.Adj (toW x) (toW y) ↔ k2PlusTwoK1Graph.Adj x y
                  rw [← f.map_adj_iff, htoW x, htoW y, sum_adj_inl] }
          · have hca : c ≠ a := fun h ↦
              f.injective.ne (by decide : (.inr 0 : Fin 2 ⊕ Fin 2) ≠ .inl 0)
                (hx2.trans ((congrArg Sum.inl h).trans hx0.symm))
            have hcb : c ≠ b := fun h ↦
              f.injective.ne (by decide : (.inr 0 : Fin 2 ⊕ Fin 2) ≠ .inl 1)
                (hx2.trans ((congrArg Sum.inl h).trans hx1.symm))
            have hnac : ¬ H.Adj a c := fun h ↦
              mt f.map_adj_iff.mp (by decide : ¬ k2PlusTwoK1Graph.Adj (.inl 0) (.inr 0))
                (by rw [hx0, hx2, sum_adj_inl]; exact h)
            have hnbc : ¬ H.Adj b c := fun h ↦
              mt f.map_adj_iff.mp (by decide : ¬ k2PlusTwoK1Graph.Adj (.inl 1) (.inr 0))
                (by rw [hx1, hx2, sum_adj_inl]; exact h)
            exact (hno_k2k1 a b c hab hca hcb).elim hnac hnbc
        · rcases hx3 : f (.inr 1) with d | ⟨⟩
          · have hda : d ≠ a := fun h ↦
              f.injective.ne (by decide : (.inr 1 : Fin 2 ⊕ Fin 2) ≠ .inl 0)
                (hx3.trans ((congrArg Sum.inl h).trans hx0.symm))
            have hdb : d ≠ b := fun h ↦
              f.injective.ne (by decide : (.inr 1 : Fin 2 ⊕ Fin 2) ≠ .inl 1)
                (hx3.trans ((congrArg Sum.inl h).trans hx1.symm))
            have hnad : ¬ H.Adj a d := fun h ↦
              mt f.map_adj_iff.mp (by decide : ¬ k2PlusTwoK1Graph.Adj (.inl 0) (.inr 1))
                (by rw [hx0, hx3, sum_adj_inl]; exact h)
            have hnbd : ¬ H.Adj b d := fun h ↦
              mt f.map_adj_iff.mp (by decide : ¬ k2PlusTwoK1Graph.Adj (.inl 1) (.inr 1))
                (by rw [hx1, hx3, sum_adj_inl]; exact h)
            exact (hno_k2k1 a b d hab hda hdb).elim hnad hnbd
          · exact f.injective.ne (by decide : (.inr 0 : Fin 2 ⊕ Fin 2) ≠ .inr 1)
              (hx2.trans hx3.symm)
      · rw [hx0, hx1] at h01; exact not_adj_sum_inl_inr _ _ h01
      · rw [hx0, hx1] at h01; exact not_adj_sum_inl_inr _ _ h01.symm
      · rw [hx0, hx1] at h01; exact sum_adj_inr.mp h01
    · refine liftNoIso (fun i ↦ ?_) hH.2.1
      fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
    · refine liftNoIso (fun i ↦ ?_) hH.2.2
      fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩

/-- Whenever `H : SimpleGraph W` possesses a universal vertex `u₀ : W`, the disjoint union
`H ⊕g (⊥ : SimpleGraph Unit)` has burning number `2` (`![.inl u₀, .inr ()]`). -/
theorem burningNumber_sum_bot_unit_of_isUniversal {W : Type*} [Fintype W] {H : SimpleGraph W}
    {u₀ : W} (hu₀ : H.IsUniversal u₀) :
    (H ⊕g (⊥ : SimpleGraph Unit)).burningNumber = 2 := by
  have : Nontrivial (W ⊕ Unit) := ⟨.inl u₀, .inr (), Sum.inl_ne_inr⟩
  refine le_antisymm ?_ (two_le_burningNumber _)
  refine burningNumber_le_of_isBurningSeq (m := 2) (x := ![.inl u₀, .inr ()]) ?_
  rw [isBurningSeq_iff]
  rintro (w | ⟨⟩)
  · refine ⟨0, ?_⟩
    by_cases hw : u₀ = w
    · subst hw; simp
    · have hadj : (H ⊕g (⊥ : SimpleGraph Unit)).Adj (.inl u₀) (.inl w) :=
        sum_adj_inl.mpr (hu₀ hw)
      simpa using edist_le (Adj.toWalk hadj)
  · exact ⟨1, by simp⟩

/-- Exact burning number of `(⊤ : SimpleGraph A) ⊕g (⊤ : SimpleGraph B)` when both `A` and `B` are
nontrivial (`K_r + K_s` with `r, s ≥ 2`): the burning number is `3`. -/
theorem burningNumber_top_sum_top {A B : Type*} [Fintype A] [Fintype B]
    [Nontrivial A] [Nontrivial B] :
    ((⊤ : SimpleGraph A) ⊕g (⊤ : SimpleGraph B)).burningNumber = 3 := by
  classical
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
  refine le_antisymm ?_ ?_
  · refine burningNumber_le_of_isBurningSeq (m := 3) (x := ![.inl a₀, .inr b₀, .inr b₀]) ?_
    rw [isBurningSeq_iff]
    rintro (a | b)
    · refine ⟨0, ?_⟩
      by_cases ha : a₀ = a
      · subst ha; simp
      · have hadj : ((⊤ : SimpleGraph A) ⊕g (⊤ : SimpleGraph B)).Adj (.inl a₀) (.inl a) :=
          sum_adj_inl.mpr ha
        exact (edist_le (Adj.toWalk hadj)).trans (by simp)
    · refine ⟨1, ?_⟩
      by_cases hb : b₀ = b
      · subst hb; simp
      · have hadj : ((⊤ : SimpleGraph A) ⊕g (⊤ : SimpleGraph B)).Adj (.inr b₀) (.inr b) :=
          sum_adj_inr.mpr hb
        simpa using edist_le (Adj.toWalk hadj)
  · have : Nontrivial (A ⊕ B) := ⟨.inl a₀, .inr b₀, Sum.inl_ne_inr⟩
    have hge2 : 2 ≤ ((⊤ : SimpleGraph A) ⊕g (⊤ : SimpleGraph B)).burningNumber :=
      two_le_burningNumber _
    have hnot2 : ¬ (((⊤ : SimpleGraph A) ⊕g (⊤ : SimpleGraph B)).burningNumber ≤ 2) := by
      rw [burningNumber_le_iff]
      rintro ⟨x, hx⟩
      rw [isBurningSeq_iff] at hx
      rcases hx0 : x 0 with a₁ | b₁
      · obtain ⟨b₁, b₂, hb_ne⟩ := exists_pair_ne B
        have hhit : ∀ b : B, x 1 = .inr b := fun b ↦ by
          obtain ⟨k, hk⟩ := hx (.inr b)
          fin_cases k
          · simp only [Fin.zero_eta, hx0] at hk
            have hne_top : ((⊤ : SimpleGraph A) ⊕g (⊤ : SimpleGraph B)).edist
                (.inl a₁) (.inr b) ≠ ⊤ :=
              (hk.trans_lt (ENat.natCast_lt_top _)).ne
            exact (not_reachable_sum_inl_inr a₁ b (reachable_of_edist_ne_top hne_top)).elim
          · simp only [Fin.mk_one, Nat.sub_self, Nat.cast_zero, nonpos_iff_eq_zero,
              edist_eq_zero_iff] at hk
            exact hk
        exact hb_ne (Sum.inr_injective ((hhit b₁).symm.trans (hhit b₂)))
      · obtain ⟨a₁, a₂, ha_ne⟩ := exists_pair_ne A
        have hhit : ∀ a : A, x 1 = .inl a := fun a ↦ by
          obtain ⟨k, hk⟩ := hx (.inl a)
          fin_cases k
          · simp only [Fin.zero_eta, hx0] at hk
            have hne_top : ((⊤ : SimpleGraph A) ⊕g (⊤ : SimpleGraph B)).edist
                (.inr b₁) (.inl a) ≠ ⊤ :=
              (hk.trans_lt (ENat.natCast_lt_top _)).ne
            exact (not_reachable_sum_inl_inr a b₁
              (reachable_of_edist_ne_top hne_top).symm).elim
          · simp only [Fin.mk_one, Nat.sub_self, Nat.cast_zero, nonpos_iff_eq_zero,
              edist_eq_zero_iff] at hk
            exact hk
        exact ha_ne (Sum.inl_injective ((hhit a₁).symm.trans (hhit a₂)))
    omega

/-- Exact burning number of `2K₂`: `twoK2Graph.burningNumber = 3`. -/
theorem burningNumber_twoK2Graph : twoK2Graph.burningNumber = 3 :=
  burningNumber_top_sum_top

end CanonicalFamilies

/-! ### Complete Disconnected Structural Classification and Burning-Number Bounds -/

section DisconnectedClassification

variable {V : Type*}

private def mkK2PlusTwoK1Embedding {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hcd_ne : c ≠ d)
    (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d) (hbc : ¬ G.Adj b c) (hbd : ¬ G.Adj b d)
    (hcd : ¬ G.Adj c d) : k2PlusTwoK1Graph ↪g G :=
  let fn : Fin 2 ⊕ Fin 2 → V | .inl 0 => a | .inl 1 => b | .inr 0 => c | .inr 1 => d
  have hac_ne : a ≠ c := fun h ↦ hbc (h ▸ hab.symm)
  have had_ne : a ≠ d := fun h ↦ hbd (h ▸ hab.symm)
  have hbc_ne : b ≠ c := fun h ↦ hac (h ▸ hab)
  have hbd_ne : b ≠ d := fun h ↦ had (h ▸ hab)
  { toFun := fn
    inj' := by
      rintro (u | u) (v | v) heq <;> fin_cases u <;> fin_cases v <;> dsimp [fn] at heq <;>
        first | rfl | exact absurd heq (by first
          | exact hab.ne | exact hab.ne.symm | exact hcd_ne | exact hcd_ne.symm
          | exact hac_ne | exact hac_ne.symm | exact had_ne | exact had_ne.symm
          | exact hbc_ne | exact hbc_ne.symm | exact hbd_ne | exact hbd_ne.symm)
    map_rel_iff' := fun {x y} ↦ by
      have hba := hab.symm
      have hca : ¬ G.Adj c a := fun h ↦ hac h.symm
      have hda : ¬ G.Adj d a := fun h ↦ had h.symm
      have hcb : ¬ G.Adj c b := fun h ↦ hbc h.symm
      have hdb : ¬ G.Adj d b := fun h ↦ hbd h.symm
      have hdc : ¬ G.Adj d c := fun h ↦ hcd h.symm
      have haa := G.loopless.irrefl a; have hbb := G.loopless.irrefl b
      have hcc := G.loopless.irrefl c; have hdd := G.loopless.irrefl d
      rcases x with u | u <;> rcases y with v | v <;> fin_cases u <;> fin_cases v <;> dsimp [fn] <;>
        first
          | exact iff_of_true (by assumption) (by decide)
          | exact iff_of_false (by assumption) (by decide) }

private lemma isClique_compl_component_of_adj {G : SimpleGraph V}
    (hfree : IsEmpty (k2PlusTwoK1Graph ↪g G)) {a b : V} (hab : G.Adj a b) :
    G.IsClique {x : V | ¬ G.Reachable a x} := by
  intro c hc d hd hcd_ne
  by_contra hcd_nadj
  have hac : ¬ G.Adj a c := fun h ↦ hc h.reachable
  have had : ¬ G.Adj a d := fun h ↦ hd h.reachable
  have hbc : ¬ G.Adj b c := fun h ↦ hc (hab.reachable.trans h.reachable)
  have hbd : ¬ G.Adj b d := fun h ↦ hd (hab.reachable.trans h.reachable)
  exact hfree.false (mkK2PlusTwoK1Embedding hab hcd_ne hac had hbc hbd hcd_nadj)

/-- **Complete structural dichotomy for disconnected `{K₂ + 2K₁, P₄, C₄}`-free graphs**:
if `G : SimpleGraph V` is disconnected (`¬ G.Connected`) and `{K₂ + 2K₁, C₄, P₄}`-free, then one of
three cases holds:
1. `G = ⊥` (edgeless graph);
2. `G` consists of a single nontrivial connected `{K₂ + 2K₁, P₄, C₄}`-free component
   `H = G.induce S` together with a single isolated vertex (`G ≃g H ⊕g (⊥ : SimpleGraph Unit)`);
3. `G` is isomorphic to `(⊤ : SimpleGraph S) ⊕g (⊤ : SimpleGraph T)` for complementary nontrivial
   cliques `S, T` (`K_r + K_s` with `r, s ≥ 2`). -/
theorem IsThresholdCovered.disconnected_structure {G : SimpleGraph V}
    (hG : IsThresholdCovered G) (hdisc : ¬ G.Connected) :
    G = ⊥ ∨
      (∃ (S : Set V), Nontrivial S ∧ (G.induce S).Connected ∧ IsThresholdCovered (G.induce S) ∧
        Nonempty (G ≃g (G.induce S) ⊕g (⊥ : SimpleGraph Unit))) ∨
      (∃ (S T : Set V), Nontrivial S ∧ Nontrivial T ∧
        Nonempty (G ≃g (⊤ : SimpleGraph S) ⊕g (⊤ : SimpleGraph T))) := by
  classical
  by_cases hbot : G = ⊥
  · exact Or.inl hbot
  · right
    have hex_edge : ∃ a b : V, G.Adj a b := by
      by_contra! hall
      apply hbot; ext u v; exact iff_of_false (hall u v) id
    obtain ⟨a₀, b₀, hab₀⟩ := hex_edge
    have : Nonempty V := ⟨a₀⟩
    let S : Set V := {x : V | G.Reachable a₀ x}
    let T : Set V := {x : V | ¬ G.Reachable a₀ x}
    have hT_ne : T.Nonempty := by
      by_contra hT_emp
      rw [Set.not_nonempty_iff_eq_empty] at hT_emp
      apply hdisc
      refine ⟨fun x y ↦ ?_⟩
      have hx : G.Reachable a₀ x := by
        by_contra hnx; exact Set.notMem_empty x (hT_emp ▸ hnx)
      have hy : G.Reachable a₀ y := by
        by_contra hny; exact Set.notMem_empty y (hT_emp ▸ hny)
      exact hx.symm.trans hy
    have hT_clique : G.IsClique T := isClique_compl_component_of_adj hG.1 hab₀
    have hS_nt : Nontrivial S :=
      ⟨⟨a₀, .rfl⟩, ⟨b₀, hab₀.reachable⟩, Subtype.coe_ne_coe.mp hab₀.ne⟩
    have hno_cross : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y := fun x hx y hy hxy ↦
      hy (hx.trans hxy.reachable)
    let eST : V ≃ S ⊕ T :=
      { toFun := fun v ↦ if hv : v ∈ S then .inl ⟨v, hv⟩ else .inr ⟨v, hv⟩
        invFun := fun | .inl x => x.1 | .inr y => y.1
        left_inv := fun v ↦ by by_cases hv : v ∈ S <;> simp [hv]
        right_inv := fun
          | .inl x => by simp [x.2]
          | .inr y => by
            have hyS : y.1 ∉ S := y.2
            simp [hyS] }
    by_cases hT_sub : Subsingleton T
    · obtain ⟨t₀, ht₀⟩ := hT_ne
      have hUniqueT : Unique T :=
        { default := ⟨t₀, ht₀⟩
          uniq := fun y ↦ Subsingleton.elim y ⟨t₀, ht₀⟩ }
      let eTUnit : T ≃ Unit := Equiv.equivPUnit T
      have hS_conn : (G.induce S).Connected := by
        have liftWalk : ∀ {u w : V} (p : G.Walk u w) (hu : u ∈ S) (hw : w ∈ S),
            (G.induce S).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
          intro u w p
          induction p with
          | nil => intros; exact .rfl
          | @cons u z w huz _ ih =>
            intro hu hw
            have hz : z ∈ S := hu.trans huz.reachable
            have hstep : (G.induce S).Adj ⟨u, hu⟩ ⟨z, hz⟩ := huz
            exact hstep.reachable.trans (ih hz hw)
        exact ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ liftWalk (hx.symm.trans hy).some hx hy⟩
      let iso1 : G ≃g (G.induce S) ⊕g (⊥ : SimpleGraph T) :=
        { toEquiv := eST
          map_rel_iff' := fun {u w} ↦ by
            by_cases hu : u ∈ S <;> by_cases hw : w ∈ S
            · simp [eST, hu, hw]
            · have heu : eST u = .inl ⟨u, hu⟩ := by simp [eST, hu]
              have hew : eST w = .inr ⟨w, hw⟩ := by simp [eST, hw]
              rw [heu, hew]
              exact ⟨fun h ↦ (not_adj_sum_inl_inr _ _ h).elim, fun h ↦ (hno_cross u hu w hw h).elim⟩
            · have heu : eST u = .inr ⟨u, hu⟩ := by simp [eST, hu]
              have hew : eST w = .inl ⟨w, hw⟩ := by simp [eST, hw]
              rw [heu, hew]
              exact ⟨fun h ↦ (not_adj_sum_inl_inr _ _ h.symm).elim,
                fun h ↦ (hno_cross w hw u hu h.symm).elim⟩
            · have heu : eST u = .inr ⟨u, hu⟩ := by simp [eST, hu]
              have hew : eST w = .inr ⟨w, hw⟩ := by simp [eST, hw]
              rw [heu, hew]
              have heq_uw : u = w :=
                congrArg Subtype.val (hT_sub.elim ⟨u, hu⟩ ⟨w, hw⟩)
              exact ⟨fun h ↦ by simp at h, fun h ↦ (G.loopless.irrefl u (heq_uw ▸ h)).elim⟩ }
      let isoUnit : (⊥ : SimpleGraph T) ≃g (⊥ : SimpleGraph Unit) :=
        { toEquiv := eTUnit, map_rel_iff' := Iff.rfl }
      exact Or.inl ⟨S, hS_nt, hS_conn, IsThresholdCovered.induce hG S,
        ⟨iso1.trans (Iso.sumCongr .refl isoUnit)⟩⟩
    · have hT_nt : Nontrivial T := not_subsingleton_iff_nontrivial.mp hT_sub
      obtain ⟨⟨c₀, hc₀T⟩, ⟨d₀, hd₀T⟩, hcd_ne⟩ := exists_pair_ne T
      have hcd_adj : G.Adj c₀ d₀ := hT_clique hc₀T hd₀T (Subtype.coe_ne_coe.mpr hcd_ne)
      have hnot_reach_c₀ : S ⊆ {x : V | ¬ G.Reachable c₀ x} := fun x hx hcx ↦
        hc₀T (hx.trans hcx.symm)
      have hS_clique : G.IsClique S :=
        (isClique_compl_component_of_adj hG.1 hcd_adj).subset hnot_reach_c₀
      let iso2 : G ≃g (⊤ : SimpleGraph S) ⊕g (⊤ : SimpleGraph T) :=
        { toEquiv := eST
          map_rel_iff' := fun {u w} ↦ by
            by_cases hu : u ∈ S <;> by_cases hw : w ∈ S
            · have heu : eST u = .inl ⟨u, hu⟩ := by simp [eST, hu]
              have hew : eST w = .inl ⟨w, hw⟩ := by simp [eST, hw]
              rw [heu, hew, sum_adj_inl]
              exact ⟨fun hne ↦ hS_clique hu hw (Subtype.coe_ne_coe.mpr hne),
                fun hadj ↦ Subtype.coe_ne_coe.mp hadj.ne⟩
            · have heu : eST u = .inl ⟨u, hu⟩ := by simp [eST, hu]
              have hew : eST w = .inr ⟨w, hw⟩ := by simp [eST, hw]
              rw [heu, hew]
              exact ⟨fun h ↦ (not_adj_sum_inl_inr _ _ h).elim,
                fun h ↦ (hno_cross u hu w hw h).elim⟩
            · have heu : eST u = .inr ⟨u, hu⟩ := by simp [eST, hu]
              have hew : eST w = .inl ⟨w, hw⟩ := by simp [eST, hw]
              rw [heu, hew]
              exact ⟨fun h ↦ (not_adj_sum_inl_inr _ _ h.symm).elim,
                fun h ↦ (hno_cross w hw u hu h.symm).elim⟩
            · have heu : eST u = .inr ⟨u, hu⟩ := by simp [eST, hu]
              have hew : eST w = .inr ⟨w, hw⟩ := by simp [eST, hw]
              rw [heu, hew, sum_adj_inr]
              exact ⟨fun hne ↦ hT_clique hu hw (Subtype.coe_ne_coe.mpr hne),
                fun hadj ↦ Subtype.coe_ne_coe.mp hadj.ne⟩ }
      exact Or.inr ⟨S, T, hS_nt, hT_nt, ⟨iso2⟩⟩

/-- For any finite `{K₂ + 2K₁, P₄, C₄}`-free graph `G` with `G ≠ ⊥ ∨ Fintype.card V ≤ 3`
(excluding edgeless graphs of order `≥ 4`, where `b(⊥) = |V| ≥ 4`), `G.burningNumber ≤ 3`. -/
theorem IsThresholdCovered.burningNumber_le_three [Fintype V] {G : SimpleGraph V}
    (hG : IsThresholdCovered G) (hne : G ≠ ⊥ ∨ Fintype.card V ≤ 3) :
    G.burningNumber ≤ 3 := by
  classical
  by_cases hconn : G.Connected
  · exact (Connected.burningNumber_le_two_of_isEmpty_p4_c4 hconn hG.2.2 hG.2.1).trans (by decide)
  · rcases hG.disconnected_structure hconn with rfl | ⟨S, _, hS_conn, hS_tc, ⟨e⟩⟩ |
      ⟨S, T, hS_nt, hT_nt, ⟨e⟩⟩
    · rcases hne with hbot | hle3
      · exact (hbot rfl).elim
      · rwa [burningNumber_bot]
    · obtain ⟨u₀, hu₀⟩ := hS_tc.exists_isUniversal hS_conn
      rw [e.burningNumber_eq, burningNumber_sum_bot_unit_of_isUniversal hu₀]
      decide
    · rw [e.burningNumber_eq, burningNumber_top_sum_top]

/-- On any finite `{K₂ + 2K₁, P₄, C₄}`-free graph `G`, `G.burningNumber = 3` holds if and only if
either `G = ⊥ ∧ Fintype.card V = 3`, or `G` is isomorphic to `(⊤ : SimpleGraph S) ⊕g
(⊤ : SimpleGraph T)` for nontrivial finite types `S, T` (`K_r + K_s` with `r, s ≥ 2`, which is
always disconnected). -/
theorem IsThresholdCovered.burningNumber_eq_three_iff [Fintype V] {G : SimpleGraph V}
    (hG : IsThresholdCovered G) :
    G.burningNumber = 3 ↔
      (G = ⊥ ∧ Fintype.card V = 3) ∨
        ∃ (S T : Set V), Nontrivial S ∧ Nontrivial T ∧
          Nonempty (G ≃g (⊤ : SimpleGraph S) ⊕g (⊤ : SimpleGraph T)) := by
  classical
  constructor
  · intro hbn3
    by_cases hconn : G.Connected
    · have hle2 := Connected.burningNumber_le_two_of_isEmpty_p4_c4 hconn hG.2.2 hG.2.1
      omega
    · rcases hG.disconnected_structure hconn with rfl | ⟨S, _, hS_conn, hS_tc, ⟨e⟩⟩ | htop2
      · rw [burningNumber_bot] at hbn3
        exact Or.inl ⟨rfl, hbn3⟩
      · obtain ⟨u₀, hu₀⟩ := hS_tc.exists_isUniversal hS_conn
        rw [e.burningNumber_eq, burningNumber_sum_bot_unit_of_isUniversal hu₀] at hbn3
        omega
      · exact Or.inr htop2
  · rintro (⟨rfl, hcard⟩ | ⟨S, T, hS_nt, hT_nt, ⟨e⟩⟩)
    · rw [burningNumber_bot, hcard]
    · rw [e.burningNumber_eq]
      exact burningNumber_top_sum_top

/-- Uniqueness of `2K₂` on `4` vertices: if a `4`-vertex `{K₂ + 2K₁, P₄, C₄}`-free graph `G` has
`G.burningNumber = 3`, then `G` is isomorphic to `twoK2Graph` (`2K₂`). -/
theorem IsThresholdCovered.nonempty_iso_twoK2Graph_of_card_four
    [Fintype V] {G : SimpleGraph V} (hG : IsThresholdCovered G) (hcard : Fintype.card V = 4)
    (hbn : G.burningNumber = 3) : Nonempty (G ≃g twoK2Graph) := by
  classical
  rcases (hG.burningNumber_eq_three_iff.mp hbn) with ⟨_, hc3⟩ | ⟨S, T, hS_nt, hT_nt, ⟨e⟩⟩
  · omega
  · have hsum_card : Fintype.card S + Fintype.card T = 4 := by
      rw [← Fintype.card_sum, ← e.card_eq, hcard]
    have hS_ge : 2 ≤ Fintype.card S := Fintype.one_lt_card
    have hT_ge : 2 ≤ Fintype.card T := Fintype.one_lt_card
    have hS_eq : Fintype.card S = 2 := by omega
    have hT_eq : Fintype.card T = 2 := by omega
    let eS : (⊤ : SimpleGraph S) ≃g (⊤ : SimpleGraph (Fin 2)) :=
      { toEquiv := Fintype.equivOfCardEq (by simpa using hS_eq)
        map_rel_iff' := fun {x y} ↦ by simp }
    let eT : (⊤ : SimpleGraph T) ≃g (⊤ : SimpleGraph (Fin 2)) :=
      { toEquiv := Fintype.equivOfCardEq (by simpa using hT_eq)
        map_rel_iff' := fun {x y} ↦ by simp }
    exact ⟨e.trans (Iso.sumCongr eS eT)⟩

/-- Complete burning-number trichotomy across all nontrivial finite `{K₂ + 2K₁, P₄, C₄}`-free
graphs:
- if `G` is connected, `G.burningNumber = 2`;
- if `G = ⊥`, `G.burningNumber = Fintype.card V`;
- if `G` is disconnected and `G ≠ ⊥`, `G.burningNumber ∈ ({2, 3} : Set ℕ)` (specifically `2` for
  `H ⊕g K₁` and `3` for `K_r ⊕g K_s`). -/
theorem IsThresholdCovered.burningNumber_cases [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : IsThresholdCovered G) :
    (G.Connected ∧ G.burningNumber = 2) ∨
      (G = ⊥ ∧ G.burningNumber = Fintype.card V) ∨
      (¬ G.Connected ∧ G ≠ ⊥ ∧ (G.burningNumber = 2 ∨ G.burningNumber = 3)) := by
  by_cases hconn : G.Connected
  · exact Or.inl ⟨hconn, hG.burningNumber_eq_two hconn⟩
  · by_cases hbot : G = ⊥
    · exact Or.inr (Or.inl ⟨hbot, hbot ▸ burningNumber_bot⟩)
    · refine Or.inr (Or.inr ⟨hconn, hbot, ?_⟩)
      have hge2 : 2 ≤ G.burningNumber := two_le_burningNumber G
      have hle3 : G.burningNumber ≤ 3 := hG.burningNumber_le_three (Or.inl hbot)
      omega

end DisconnectedClassification

/-! ### Disconnected Edge-Case Counterexamples -/

section Counterexamples

/-- `emptyGraph (Fin 4)` ($\overline{K}_4$) is a nontrivial finite `{K₂ + 2K₁, P₄, C₄}`-free graph
whose burning number is `4 > 3`. -/
theorem emptyGraph_four_thresholdCovered_burningNumber_four :
    IsThresholdCovered (emptyGraph (Fin 4)) ∧
      (emptyGraph (Fin 4)).burningNumber = 4 := by
  refine ⟨?_, ?_⟩
  · rw [emptyGraph_eq_bot]; exact isThresholdCovered_bot
  · rw [burningNumber_emptyGraph, Fintype.card_fin]

/-- Negative witness refuting the unguarded `burningNumber ≤ 3` bound for `{K₂ + 2K₁, P₄, C₄}`-free
graphs across nontrivial finite graphs (`|V| ≥ 2`). -/
theorem not_forall_isThresholdCovered_burningNumber_le_three :
    ¬ (∀ n : ℕ, ∀ G : SimpleGraph (Fin (n + 2)),
      IsThresholdCovered G → G.burningNumber ≤ 3) := by
  intro h
  have hle := h 2 (emptyGraph (Fin 4)) emptyGraph_four_thresholdCovered_burningNumber_four.1
  have h4 := emptyGraph_four_thresholdCovered_burningNumber_four.2
  omega

/-- The `4`-vertex diamond graph is threshold covered (`{K₂ + 2K₁, P₄, C₄}`-free). -/
theorem isThresholdCovered_diamondGraph : IsThresholdCovered diamondGraph := by
  refine ⟨⟨fun f ↦ ?_⟩, isThresholdGraph_diamondGraph.isEmpty_cycleGraph_four_embedding,
    isThresholdGraph_diamondGraph.isEmpty_pathGraph_four_embedding⟩
  have huniv1 : diamondGraph.IsUniversal 1 := by
    intro w hw; rw [diamondGraph_adj]; fin_cases w <;> simp_all
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩).2
  obtain ⟨z, hz⟩ := hsurj 1
  have hnonAdj : ∃ z' : Fin 2 ⊕ Fin 2, z ≠ z' ∧ ¬ k2PlusTwoK1Graph.Adj z z' := by
    rcases z with u | u <;> fin_cases u
    · exact ⟨.inr 0, by decide, by decide⟩
    · exact ⟨.inr 0, by decide, by decide⟩
    · exact ⟨.inr 1, by decide, by decide⟩
    · exact ⟨.inr 0, by decide, by decide⟩
  obtain ⟨z', hzz', hnadj⟩ := hnonAdj
  have hne_f : f z ≠ f z' := f.injective.ne hzz'
  have hadj_diam : diamondGraph.Adj (f z) (f z') := hz ▸ huniv1 (hz ▸ hne_f)
  exact hnadj (f.map_adj_iff.mp hadj_diam)

/-- Not every `{K₂ + 2K₁, P₄, C₄}`-free graph is non-split: `diamondGraph` is both threshold
covered and split. -/
theorem diamondGraph_isThresholdCovered_and_isSplit :
    IsThresholdCovered diamondGraph ∧ diamondGraph.IsSplit :=
  ⟨isThresholdCovered_diamondGraph, isSplit_diamondGraph⟩

/-- `diamondGraph ⊕g (⊥ : SimpleGraph Unit)` is a disconnected edge-bearing
`{K₂ + 2K₁, P₄, C₄}`-free graph on `5` vertices whose burning number is `2` (not `3`). -/
theorem diamond_sum_bot_thresholdCovered_burningNumber_two :
    IsThresholdCovered (diamondGraph ⊕g (⊥ : SimpleGraph Unit)) ∧
      ¬ (diamondGraph ⊕g (⊥ : SimpleGraph Unit)).Connected ∧
      diamondGraph ⊕g (⊥ : SimpleGraph Unit) ≠ ⊥ ∧
      (diamondGraph ⊕g (⊥ : SimpleGraph Unit)).burningNumber = 2 := by
  refine ⟨isThresholdCovered_sum_bot_unit_iff.mpr
    ⟨isThresholdCovered_diamondGraph, fun a b c hab hca hcb ↦ ?_⟩,
    not_connected_sum, ?_,
    burningNumber_sum_bot_unit_of_isUniversal exists_isUniversal_diamondGraph.choose_spec⟩
  · fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [diamondGraph_adj]
  · intro hbot
    have hadj : (diamondGraph ⊕g (⊥ : SimpleGraph Unit)).Adj (.inl 0) (.inl 1) :=
      sum_adj_inl.mpr (by decide)
    rw [hbot] at hadj
    exact hadj

/-- `2K₃ = (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))` on `6` vertices is
`{K₂ + 2K₁, P₄, C₄}`-free, non-split, disconnected, has zero universal (dominating) vertices, has
burning number `3`, and is not isomorphic to `2K₂`. -/
theorem two_k3_thresholdCovered_burningNumber_three_not_iso_twoK2 :
    IsThresholdCovered ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))) ∧
      ¬ ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))).IsSplit ∧
      ¬ ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))).Connected ∧
      (∀ v : Fin 3 ⊕ Fin 3,
        ¬ ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))).IsUniversal v) ∧
      ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))).burningNumber = 3 ∧
      IsEmpty (((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))) ≃g twoK2Graph) := by
  let G := (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))
  refine ⟨isThresholdCovered_top_sum_top (Fin 3) (Fin 3), ?_, not_connected_sum, ?_,
    burningNumber_top_sum_top, ⟨fun e ↦ ?_⟩⟩
  · intro hsplit
    let emb : twoK2Graph ↪g G :=
      Embedding.sum
        { toFun := fun i ↦ ⟨i.val, by omega⟩
          inj' := fun i j h ↦ Fin.ext (Fin.mk.inj h)
          map_rel_iff' := fun {i j} ↦ by simp [Fin.ext_iff] }
        { toFun := fun i ↦ ⟨i.val, by omega⟩
          inj' := fun i j h ↦ Fin.ext (Fin.mk.inj h)
          map_rel_iff' := fun {i j} ↦ by simp [Fin.ext_iff] }
    exact not_isSplit_twoK2Graph (emb.isSplit hsplit)
  · rintro (a | b) huniv
    · exact not_adj_sum_inl_inr a (0 : Fin 3) (huniv Sum.inl_ne_inr)
    · exact not_adj_sum_inl_inr (0 : Fin 3) b (huniv Sum.inr_ne_inl).symm
  · have hcard := e.card_eq
    have h6 : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by decide
    have h4 : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by decide
    omega

/-- Negative witness refuting uniqueness of `2K₂` among nontrivial finite `{K₂ + 2K₁, P₄, C₄}`-free
graphs with burning number `3`: `2K₃` has burning number `3` yet is not isomorphic to `2K₂`. -/
theorem not_forall_isThresholdCovered_burningNumber_eq_three_iso_twoK2 :
    ¬ (∀ n : ℕ, ∀ G : SimpleGraph (Fin (n + 2)),
      IsThresholdCovered G → G.burningNumber = 3 → Nonempty (G ≃g twoK2Graph)) := by
  intro h
  let G := (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))
  let e6 : Fin 3 ⊕ Fin 3 ≃ Fin 6 := Fintype.equivFin (Fin 3 ⊕ Fin 3)
  let G6 : SimpleGraph (Fin 6) := G.comap e6.symm
  let iso : G6 ≃g G := Iso.comap e6.symm G
  have htc : IsThresholdCovered G6 :=
    (Iso.isThresholdCovered_iff iso).mpr
      two_k3_thresholdCovered_burningNumber_three_not_iso_twoK2.1
  have hbn : G6.burningNumber = 3 :=
    iso.burningNumber_eq.trans two_k3_thresholdCovered_burningNumber_three_not_iso_twoK2.2.2.2.2.1
  obtain ⟨e⟩ := h 4 G6 htc hbn
  exact two_k3_thresholdCovered_burningNumber_three_not_iso_twoK2.2.2.2.2.2.false (iso.symm.trans e)

/-- Adjoining a dominating vertex via `SimpleGraph.coneGraph` always produces a universal vertex
(specifically `none`). -/
theorem exists_isUniversal_coneGraph {W : Type*} (G : SimpleGraph W) :
    ∃ v : Option W, (coneGraph G).IsUniversal v :=
  ⟨none, fun w hw ↦ by
    cases w with
    | none => exact absurd rfl hw
    | some u => exact coneGraph_adj_none_some G u⟩

/-- Witness showing not every `{K₂ + 2K₁, P₄, C₄}`-free (nor every non-split threshold-covered)
graph arises from `2K₂` by adding dominating vertices: `2K₃` has no universal vertex and is not
isomorphic to `2K₂`. -/
theorem not_all_isThresholdCovered_from_twoK2_cones :
    ∃ (n : ℕ) (G : SimpleGraph (Fin (n + 2))),
      IsThresholdCovered G ∧ ¬ G.IsSplit ∧ IsEmpty (G ≃g twoK2Graph) ∧
        ∀ v : Fin (n + 2), ¬ G.IsUniversal v := by
  let G := (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))
  let e6 : Fin 3 ⊕ Fin 3 ≃ Fin 6 := Fintype.equivFin (Fin 3 ⊕ Fin 3)
  let G6 : SimpleGraph (Fin 6) := G.comap e6.symm
  let iso : G6 ≃g G := Iso.comap e6.symm G
  have h := two_k3_thresholdCovered_burningNumber_three_not_iso_twoK2
  refine ⟨4, G6, (Iso.isThresholdCovered_iff iso).mpr h.1, fun hs ↦ h.2.1 ((iso.isSplit_iff).mp hs),
    ⟨fun e ↦ h.2.2.2.2.2.false (iso.symm.trans e)⟩, fun v hv ↦ ?_⟩
  refine h.2.2.2.1 (iso v) fun w hw ↦ ?_
  have hne : v ≠ iso.symm w := fun heq ↦ hw (by simp [heq])
  have hadj : G.Adj (iso v) (iso (iso.symm w)) := (iso.map_adj_iff).mpr (hv hne)
  simpa only [RelIso.apply_symm_apply] using hadj

end Counterexamples

end Papers.arxiv_2606_04178
