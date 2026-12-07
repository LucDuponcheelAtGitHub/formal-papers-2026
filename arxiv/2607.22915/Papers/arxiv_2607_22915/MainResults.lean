module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Clow, "MAD Phase Transitions in
   the Oriented Chromatic Number", arXiv:2607.22915, https://arxiv.org/abs/2607.22915. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22915.ComprehensiveExistence
public import Papers.arxiv_2607_22915.UniversalTarget

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Main Oriented Chromatic Bounds, MAD Phase Transition, and Open Conjecture

This module formalizes the main theorems, corollaries, and open conjecture of Alexander Clow,
*MAD Phase Transitions in the Oriented Chromatic Number* (`arXiv:2607.22915`):

1. **Main oriented chromatic number bound (`Theorem: main`, `paper.tex:184-192, 773-798`)**:
   `main_oriented_chromatic_bound`, proving
   `χ_o(G) ≤ 6 * √(1 + 9 * d ^ 2 / 4) * d * 8 ^ d * √|V|` for every finite `d`-degenerate
   simple graph `G` with `2 ≤ d`.
2. **Tight `Θ(√n)` scaling below fixed MAD threshold `r ≥ 4` (`Corollary`, `paper.tex:195-199`)**:
   `maxOrientedChromaticNumberBelowMAD` and `mad_lt_oriented_chromatic_theta`, combining
   `main_oriented_chromatic_bound` with `1`-subdivisions of cliques (`oneSubdivisionCliqueGraph`).
3. **MAD phase transition (`Corollary: Phase`, `paper.tex:202-239`)**: `mad_phase_transition`,
   proving that `χ_o(G) ≥ n ^ (1 / 2 + ε)` (`0 < ε ≤ 1 / 2`) forces
   `mad(G) ≥ (ε / 3) * log_2(n) - (2 / 3) * log_2(log_2(n)) - log_2(13) / 3`.
4. **Open conjecture (`Conjecture`, `paper.tex:880-887`)**:
   `ClowDegenerateOrientedChromaticConjecture`, stating the conjectured `c * 2 ^ d * √n` lower
   bound for `d`-degenerate graphs (`d ≥ 2`).

## Main declarations

- `main_oriented_chromatic_bound`
- `maxOrientedChromaticNumberBelowMAD`, `mad_lt_oriented_chromatic_theta`
- `mad_phase_transition`
- `ClowDegenerateOrientedChromaticConjecture`

## Source correspondence

- `paper.tex` (`arXiv:2607.22915`):
  - `Theorem: main` (`paper.tex:184-192, 773-798`): `main_oriented_chromatic_bound`.
  - `Corollary` (`paper.tex:195-199`): `maxOrientedChromaticNumberBelowMAD`,
    `mad_lt_oriented_chromatic_theta`.
  - `Corollary: Phase` (`paper.tex:202-239`): `mad_phase_transition`.
  - `Conjecture` (`paper.tex:880-887`): `ClowDegenerateOrientedChromaticConjecture`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2607_22915

/-! ### 1. Main Oriented Chromatic Number Bound (`Theorem: main`, `paper.tex:184-192, 773-798`) -/

section MainTheorem

/-- **Main Theorem (`Theorem: main`, `paper.tex:184-192, 773-798`)**: let `2 ≤ d` and let `G` be
a finite `d`-degenerate simple graph on `V`. Then
`χ_o(G) ≤ coeffD d * 8 ^ d * √|V| = 6 * √(1 + 9 * d ^ 2 / 4) * d * 8 ^ d * √|V|`. -/
theorem main_oriented_chromatic_bound {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hdeg : G.IsSubgraphDegenerate d) :
    (simpleOrientedChromaticNumber G : ℝ) ≤
      coeffD d * (8 : ℝ) ^ d * Real.sqrt (Fintype.card V) := by
  set n := Fintype.card V
  by_cases hn_small : n < 196
  · rcases eq_or_ne n 0 with hn0 | hn_ne0
    · have hchi0 : simpleOrientedChromaticNumber G = 0 :=
        Nat.eq_zero_of_le_zero ((simpleOrientedChromaticNumber_le_card G).trans (by omega))
      simp [hchi0, hn0]
    · have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn_ne0
      have hchi_le_n : (simpleOrientedChromaticNumber G : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr (simpleOrientedChromaticNumber_le_card G)
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ 14 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14)]
        apply Real.sqrt_le_sqrt
        have hcast : (n : ℝ) ≤ 196 := by exact_mod_cast hn_small.le
        linarith
      have hcoeff_ge : (36 : ℝ) ≤ coeffD d := by
        have hd_real : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
        have h9 := nine_mul_sq_le_coeffD d
        nlinarith
      have hpow_ge : (64 : ℝ) ≤ (8 : ℝ) ^ d := by
        have hnat : 8 ^ 2 ≤ 8 ^ d := Nat.pow_le_pow_right (by norm_num) hd
        exact_mod_cast hnat
      have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
      calc (simpleOrientedChromaticNumber G : ℝ) ≤ (n : ℝ) := hchi_le_n
        _ = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
            (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
        _ ≤ 14 * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_right hsqrt_le hsqrt_pos.le
        _ ≤ coeffD d * (8 : ℝ) ^ d * Real.sqrt (n : ℝ) := by
            have hprod : (14 : ℝ) ≤ coeffD d * (8 : ℝ) ^ d := by nlinarith
            exact mul_le_mul_of_nonneg_right hprod hsqrt_pos.le
  · have hn_ge : 196 ≤ n := Nat.le_of_not_lt hn_small
    let k := 3 * d - 1
    let r := coeffD d * Real.sqrt (n : ℝ)
    have hk_ge5 : 5 ≤ k := by omega
    have hr_ge : 14 * (k : ℝ) ^ 2 ≤ r := by
      have hsqrt_ge : 14 ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14)]
        apply Real.sqrt_le_sqrt
        have hcast : (196 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
        linarith
      have hk_sq_le : ((k : ℝ)) ^ 2 ≤ 9 * (d : ℝ) ^ 2 := by
        have hk_le : (k : ℝ) ≤ 3 * (d : ℝ) := by
          have : k ≤ 3 * d := Nat.sub_le (3 * d) 1
          exact_mod_cast this
        nlinarith [Nat.cast_nonneg (α := ℝ) d]
      have h9 := nine_mul_sq_le_coeffD d
      dsimp only [r]
      nlinarith
    obtain ⟨N, T, hN_le, hTor, hT_real⟩ := exists_real_comprehensive (by omega : 3 ≤ k) hr_ge
    have hchi_le_N : simpleOrientedChromaticNumber G ≤ N := by
      rw [simpleOrientedChromaticNumber_le_iff]
      intro D hDG
      obtain ⟨φ⟩ := critical_upper hd hDG hdeg ⟨hTor, hT_real⟩
      exact Digraph.orientedColorable_iff_exists_isOriented_hom.mpr ⟨T, hTor, ⟨φ⟩⟩
    have hpow_id : 2 * (2 : ℝ) ^ k = (8 : ℝ) ^ d := by
      have hk_add : k + 1 = 3 * d := Nat.sub_add_cancel (by omega)
      calc 2 * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) := by rw [pow_succ']
        _ = (2 : ℝ) ^ (3 * d) := by rw [hk_add]
        _ = ((2 : ℝ) ^ 3) ^ d := by rw [pow_mul]
        _ = (8 : ℝ) ^ d := by norm_num
    calc (simpleOrientedChromaticNumber G : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hchi_le_N
      _ ≤ 2 * r * (2 : ℝ) ^ k := hN_le
      _ = coeffD d * (2 * (2 : ℝ) ^ k) * Real.sqrt (n : ℝ) := by dsimp only [r]; ring
      _ = coeffD d * (8 : ℝ) ^ d * Real.sqrt (n : ℝ) := by rw [hpow_id]

end MainTheorem

/-! ### 2. Tight `Θ(√n)` Scaling Below Fixed MAD Threshold (`Corollary`, `paper.tex:195-199`) -/

section TightMadTheta

/-- Maximum oriented chromatic number `f(n, r)` of a simple graph on `n` vertices with maximum
average degree strictly less than `r` (`paper.tex:196-198`). -/
@[expose] noncomputable def maxOrientedChromaticNumberBelowMAD (n : ℕ) (r : ℝ) : ℕ :=
  sSup {c : ℕ | ∃ G : SimpleGraph (Fin n),
    G.maxAverageDegree < r ∧ simpleOrientedChromaticNumber G = c}

private lemma bddAbove_orientedChromaticBelowMAD (n : ℕ) (r : ℝ) :
    BddAbove {c : ℕ | ∃ G : SimpleGraph (Fin n),
      G.maxAverageDegree < r ∧ simpleOrientedChromaticNumber G = c} := by
  refine ⟨n, ?_⟩
  rintro c ⟨G, _, rfl⟩
  simpa [Fintype.card_fin] using simpleOrientedChromaticNumber_le_card G

private lemma card_lt_pairs_fin (m : ℕ) :
    Fintype.card {e : Fin m × Fin m // e.1 < e.2} = m * (m - 1) / 2 := by
  let S_lt := Finset.univ.filter fun e : Fin m × Fin m ↦ e.1 < e.2
  let S_gt := Finset.univ.filter fun e : Fin m × Fin m ↦ e.2 < e.1
  let S_eq := Finset.univ.filter fun e : Fin m × Fin m ↦ e.1 = e.2
  have hswap : #S_gt = #S_lt :=
    Finset.card_bij (fun e _ ↦ (e.2, e.1))
      (fun e he ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun e he ↦ ⟨(e.2, e.1), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, rfl⟩)
  have hdiag : #S_eq = m := by
    trans #(Finset.univ : Finset (Fin m))
    · exact Finset.card_bij (fun e _ ↦ e.1)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun e₁ he₁ e₂ he₂ h ↦ Prod.ext h
          ((Finset.mem_filter.mp he₁).2.symm.trans
            (h.trans (Finset.mem_filter.mp he₂).2)))
        (fun i _ ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    · exact Finset.card_fin m
  have hunion : S_lt ∪ (S_gt ∪ S_eq) = Finset.univ := by
    ext e
    simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy e.1 e.2 with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h3)
  have hdisj1 : Disjoint S_gt S_eq := Finset.disjoint_left.mpr fun e h1 h2 ↦
    ne_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hdisj2 : Disjoint S_lt (S_gt ∪ S_eq) := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    rcases Finset.mem_union.mp h2 with h2' | h2'
    · exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2').2
    · exact ne_of_lt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2').2
  have htot : #S_lt + (#S_gt + #S_eq) = m * m := by
    rw [← Finset.card_union_of_disjoint hdisj1,
      ← Finset.card_union_of_disjoint hdisj2, hunion, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
  rw [Fintype.card_subtype]
  change #S_lt = m * (m - 1) / 2
  cases m with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_sub, Nat.zero_div] at htot ⊢
    omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hmul_id : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
    omega

private lemma exists_subdiv_graph_of_bounds {n m : ℕ} (hn : 1 ≤ n)
    (hm_lower : m * (m + 1) / 2 ≤ n) :
    ∃ Gn : SimpleGraph (Fin n),
      Gn.maxAverageDegree < 4 ∧ m ≤ simpleOrientedChromaticNumber Gn := by
  classical
  have hcard_subdiv : Fintype.card (SubdivVert m) ≤ n := by
    rw [Fintype.card_sum, Fintype.card_fin, card_lt_pairs_fin m]
    have heq_sum : m + m * (m - 1) / 2 = m * (m + 1) / 2 := by
      cases m with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel]
        have h1 : (k + 1) + (k + 1) * k / 2 = (2 * (k + 1) + (k + 1) * k) / 2 := by omega
        have h2 : 2 * (k + 1) + (k + 1) * k = (k + 1) * (k + 2) := by ring
        rw [h1, h2]
    omega
  let embV : SubdivVert m ↪ Fin n :=
    (Fintype.equivFin (SubdivVert m)).toEmbedding.trans (Fin.castLEEmb hcard_subdiv)
  let Gn : SimpleGraph (Fin n) :=
    { Adj := fun x y ↦ ∃ (a b : SubdivVert m), embV a = x ∧ embV b = y ∧
        (oneSubdivisionCliqueGraph m).Adj a b
      symm := ⟨by
        intro x y ⟨a, b, ha, hb, hab⟩
        exact ⟨b, a, hb, ha, hab.symm⟩⟩
      loopless := ⟨by
        intro x ⟨a, b, ha, hb, hab⟩
        have hab_eq : a = b := embV.injective (ha.trans hb.symm)
        exact (oneSubdivisionCliqueGraph m).loopless.irrefl a (hab_eq ▸ hab)⟩ }
  have hGn_deg2 : Gn.IsSubgraphDegenerate 2 := by
    rw [SimpleGraph.isSubgraphDegenerate_iff_forall_induce]
    intro S hS
    by_cases hex_out : ∃ x ∈ S, x ∉ Set.range embV
    · obtain ⟨x, hxS, hx_not⟩ := hex_out
      refine ⟨⟨x, hxS⟩, ?_⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hempty : ∀ inst : Fintype ((Gn.induce (S : Set (Fin n))).neighborSet ⟨x, hxS⟩),
          @SimpleGraph.neighborFinset _ (Gn.induce (S : Set (Fin n))) ⟨x, hxS⟩ inst = ∅ := by
        intro inst
        ext ⟨y, hyS⟩
        simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj,
          Function.Embedding.coe_subtype, Finset.notMem_empty, iff_false]
        rintro ⟨a, _, ha, _, _⟩
        exact hx_not ⟨a, ha⟩
      simp [hempty]
    · push Not at hex_out
      let T : Finset (SubdivVert m) := Finset.univ.filter fun a ↦ embV a ∈ S
      have hT_ne : T.Nonempty := by
        obtain ⟨x₀, hx₀⟩ := hS
        obtain ⟨a₀, ha₀⟩ := hex_out x₀ hx₀
        exact ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀ ▸ hx₀⟩⟩
      have hdegT := SimpleGraph.isSubgraphDegenerate_iff_forall_induce.mp
        (isSubgraphDegenerate_two_oneSubdivisionCliqueGraph m) T hT_ne
      obtain ⟨⟨a, haT⟩, hdeg_a⟩ := hdegT
      have haS : embV a ∈ S := (Finset.mem_filter.mp haT).2
      refine ⟨⟨embV a, haS⟩, ?_⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg_a ⊢
      refine (Finset.card_le_card_of_injOn
        (fun y : ↑S ↦ (⟨(hex_out y.1 y.2).choose,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hex_out y.1 y.2).choose_spec.symm ▸ y.2⟩⟩ : ↑T))
        (fun y hy ↦ by
          rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy ⊢
          rcases hy with ⟨a', b', ha', hb', hadj⟩
          have ha_eq : a' = a := embV.injective ha'
          have hb_eq : b' = (hex_out y.1 y.2).choose :=
            embV.injective (hb'.trans (hex_out y.1 y.2).choose_spec.symm)
          change (oneSubdivisionCliqueGraph m).Adj a (hex_out y.1 y.2).choose
          rw [← ha_eq, ← hb_eq]
          exact hadj)
        (fun y₁ _ y₂ _ heq ↦ by
          have hch : (hex_out y₁.1 y₁.2).choose = (hex_out y₂.1 y₂.2).choose :=
            congrArg Subtype.val heq
          apply Subtype.ext
          rw [← (hex_out y₁.1 y₁.2).choose_spec, ← (hex_out y₂.1 y₂.2).choose_spec, hch])).trans
        hdeg_a
  have hGn_mad : Gn.maxAverageDegree < 4 := by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    have hlt4 := mad_lt_two_mul_of_isDegenerate (by decide : 1 ≤ 2) hGn_deg2
    norm_num at hlt4
    exact hlt4
  let emb_sub : oneSubdivisionCliqueGraph m ↪g Gn :=
    { toEmbedding := embV
      map_rel_iff' := by
        intro a b
        constructor
        · rintro ⟨a', b', ha, hb, hadj⟩
          exact (embV.injective ha) ▸ (embV.injective hb) ▸ hadj
        · intro hadj
          exact ⟨a, b, rfl, rfl, hadj⟩ }
  have hm_le_chi : m ≤ simpleOrientedChromaticNumber Gn := by
    have h1 := le_simpleOrientedChromaticNumber_oneSubdivisionCliqueGraph m
    have h2 : simpleOrientedChromaticNumber (oneSubdivisionCliqueGraph m) ≤
        simpleOrientedChromaticNumber Gn := by
      rw [simpleOrientedChromaticNumber_le_iff]
      intro D₁ hD₁
      obtain ⟨D_bg, hD_bg⟩ := SimpleGraph.exists_isOrientationOf Gn
      let D₀ : Digraph (Fin n) :=
        { Adj := fun x y ↦
            if hx : x ∈ Set.range embV then
              if hy : y ∈ Set.range embV then
                D₁.Adj hx.choose hy.choose
              else D_bg.Adj x y
            else D_bg.Adj x y }
      have hD₀ : D₀.IsOrientationOf Gn := by
        rw [Digraph.isOrientationOf_iff]
        refine ⟨fun x y hxy hyx ↦ ?_, ?_⟩
        · dsimp only [D₀] at hxy hyx
          split_ifs at hxy hyx with hx hy
          · exact hD₁.isOriented.not_adj_symm hxy hyx
          · exact hD_bg.isOriented.not_adj_symm hxy hyx
          · exact hD_bg.isOriented.not_adj_symm hxy hyx
          · exact hD_bg.isOriented.not_adj_symm hxy hyx
        · ext x y
          simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq, D₀]
          by_cases hx : x ∈ Set.range embV
          · by_cases hy : y ∈ Set.range embV
            · simp only [hx, hy, ↓reduceDIte]
              have hxy_eq := congrFun (congrFun
                (SimpleGraph.ext_iff.mp hD₁.toSimpleGraphInclusive_eq) hx.choose) hy.choose
              simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq] at hxy_eq
              constructor
              · rintro ⟨hne, hadj⟩
                have hne' : hx.choose ≠ hy.choose := fun h ↦
                  hne (hx.choose_spec.symm.trans ((congrArg embV h).trans hy.choose_spec))
                have hadj1 : (oneSubdivisionCliqueGraph m).Adj hx.choose hy.choose :=
                  hxy_eq ▸ ⟨hne', hadj⟩
                exact hx.choose_spec ▸ hy.choose_spec ▸ emb_sub.map_rel_iff.mpr hadj1
              · intro hgn
                have hadj1 : (oneSubdivisionCliqueGraph m).Adj hx.choose hy.choose :=
                  emb_sub.map_rel_iff.mp (hx.choose_spec.symm ▸ hy.choose_spec.symm ▸ hgn)
                have hne_ch : hx.choose ≠ hy.choose :=
                  (oneSubdivisionCliqueGraph m).ne_of_adj hadj1
                have hne_xy : x ≠ y := fun h ↦ hne_ch
                  (embV.injective (hx.choose_spec.trans (h.trans hy.choose_spec.symm)))
                exact ⟨hne_xy, (hxy_eq.symm ▸ hadj1).2⟩
            · simp only [hx, hy, ↓reduceDIte]
              have hbg := congrFun (congrFun
                (SimpleGraph.ext_iff.mp hD_bg.toSimpleGraphInclusive_eq) x) y
              simpa [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq] using hbg
          · simp only [hx, ↓reduceDIte]
            have hbg := congrFun (congrFun
              (SimpleGraph.ext_iff.mp hD_bg.toSimpleGraphInclusive_eq) x) y
            simpa [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq] using hbg
      have hcol : D₀.OrientedColorable (simpleOrientedChromaticNumber Gn) :=
        (simpleOrientedChromaticNumber_le_iff Gn (simpleOrientedChromaticNumber Gn)).mp
          le_rfl D₀ hD₀
      refine hcol.of_hom ⟨fun a ↦ embV a, fun {a b} hab ↦ ?_⟩
      have ha : embV a ∈ Set.range embV := ⟨a, rfl⟩
      have hb : embV b ∈ Set.range embV := ⟨b, rfl⟩
      dsimp only [D₀]
      simp only [ha, hb, ↓reduceDIte]
      have ha_eq : ha.choose = a := embV.injective ha.choose_spec
      have hb_eq : hb.choose = b := embV.injective hb.choose_spec
      rwa [ha_eq, hb_eq]
    exact h1.trans h2
  exact ⟨Gn, hGn_mad, hm_le_chi⟩

/-- **Corollary (`paper.tex:195-199`)**: for every constant `r ≥ 4`, the maximum oriented chromatic
number `f(n, r)` of an `n`-vertex graph with `mad(G) < r` satisfies `f(n, r) = Θ(√n)`, i.e.,
there exist constants `0 < c₁ ≤ c₂` depending only on `r` such that
`c₁ * √n ≤ f(n, r) ≤ c₂ * √n` for all `n ≥ 1`. -/
theorem mad_lt_oriented_chromatic_theta {r : ℝ} (hr : 4 ≤ r) :
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ, 1 ≤ n →
        c₁ * Real.sqrt (n : ℝ) ≤ (maxOrientedChromaticNumberBelowMAD n r : ℝ) ∧
        (maxOrientedChromaticNumberBelowMAD n r : ℝ) ≤ c₂ * Real.sqrt (n : ℝ) := by
  let d : ℕ := max 2 (Nat.floor r)
  have hd2 : 2 ≤ d := le_max_left 2 _
  let c₂ : ℝ := coeffD d * (8 : ℝ) ^ d
  have hc₂_pos : 0 < c₂ := by
    have := coeffD_pos (by omega : 1 ≤ d)
    positivity
  refine ⟨1 / 2, c₂, by norm_num, hc₂_pos, fun n hn ↦ ⟨?_, ?_⟩⟩
  · have hex_m : ∃ m : ℕ, n < (m + 1) * (m + 2) / 2 := by
      refine ⟨n, ?_⟩
      have hmul : 2 * n + 2 ≤ (n + 1) * (n + 2) := by nlinarith
      omega
    let m : ℕ := Nat.find hex_m
    have hm_upper : n < (m + 1) * (m + 2) / 2 := Nat.find_spec hex_m
    have hm_pos : 1 ≤ m := by
      by_contra hlt
      have hm0 : m = 0 := by omega
      rw [hm0] at hm_upper
      omega
    have hm_lower : m * (m + 1) / 2 ≤ n := by
      have hprev : ¬ (n < ((m - 1) + 1) * ((m - 1) + 2) / 2) :=
        Nat.find_min hex_m (by omega : m - 1 < m)
      have h1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm_pos
      have h2 : (m - 1) + 2 = m + 1 := by omega
      rw [h1, h2] at hprev
      omega
    obtain ⟨Gn, hGn_mad4, hm_le_chi⟩ := exists_subdiv_graph_of_bounds hn hm_lower
    have hGn_mad : Gn.maxAverageDegree < r := by linarith
    have hchi_le_sup : simpleOrientedChromaticNumber Gn ≤ maxOrientedChromaticNumberBelowMAD n r :=
      le_csSup (bddAbove_orientedChromaticBelowMAD n r) ⟨Gn, hGn_mad, rfl⟩
    have hsqrt_n_le : Real.sqrt (n : ℝ) ≤ 2 * (m : ℝ) := by
      have hn_lt_3msq : n ≤ 3 * m ^ 2 := by
        have hprod : (m + 1) * (m + 2) ≤ 6 * m ^ 2 := by nlinarith
        omega
      calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((2 * (m : ℝ)) ^ 2) := by
            apply Real.sqrt_le_sqrt
            have hcast : (n : ℝ) ≤ 3 * (m : ℝ) ^ 2 := by exact_mod_cast hn_lt_3msq
            nlinarith [Nat.cast_nonneg (α := ℝ) m]
        _ = 2 * (m : ℝ) := Real.sqrt_sq (by positivity)
    have hm_le_sup : (m : ℝ) ≤ (maxOrientedChromaticNumberBelowMAD n r : ℝ) :=
      Nat.cast_le.mpr (hm_le_chi.trans hchi_le_sup)
    linarith
  · let S : Set ℕ := {c : ℕ | ∃ G : SimpleGraph (Fin n),
        G.maxAverageDegree < r ∧ simpleOrientedChromaticNumber G = c}
    have hnonempty : S.Nonempty :=
      ⟨simpleOrientedChromaticNumber ⊥, ⊥,
        by simp [SimpleGraph.maxAverageDegree_bot]; linarith, rfl⟩
    obtain ⟨G, hmad, hchi_eq⟩ := Nat.sSup_mem hnonempty (bddAbove_orientedChromaticBelowMAD n r)
    have hsup_eq : maxOrientedChromaticNumberBelowMAD n r = simpleOrientedChromaticNumber G :=
      hchi_eq.symm
    rw [hsup_eq]
    have hmad_lt_d1 : G.maxAverageDegree < ((d + 1 : ℕ) : ℝ) := by
      have hr_lt : r < ((Nat.floor r + 1 : ℕ) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one r
      have hfl_le : ((Nat.floor r + 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right (le_max_right 2 (Nat.floor r)) 1
      linarith
    have hdeg_d : G.IsSubgraphDegenerate d := by
      push_cast at hmad_lt_d1
      exact SimpleGraph.isSubgraphDegenerate_of_maxAverageDegree_lt hmad_lt_d1
    simpa [Fintype.card_fin, c₂] using main_oriented_chromatic_bound hd2 hdeg_d

end TightMadTheta

/-! ### 3. MAD Phase Transition (`Corollary: Phase`, `paper.tex:202-239`) -/

section PhaseTransition

private lemma logb_two_thirteen_pos : 0 < Real.logb 2 13 :=
  Real.logb_pos (by norm_num) (by norm_num)

private lemma logb_two_nine_lt_thirteen : Real.logb 2 9 < Real.logb 2 13 :=
  Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

/-- **Corollary (`Corollary: Phase`, `paper.tex:202-239`)**: let `0 < ε ≤ 1 / 2`. If `G` is a
finite simple graph on `V` with `2 ≤ |V|` (so `log_2(|V|) ≥ 1 > 0`, placing `log_2(log_2(|V|))`
inside the positive domain `(0, ∞)`) and `χ_o(G) ≥ n ^ (1 / 2 + ε)`, then
`mad(G) ≥ (ε / 3) * log_2(n) - (2 / 3) * log_2(log_2(n)) - log_2(13) / 3`. -/
theorem mad_phase_transition {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    {V : Type*} [Fintype V] (hn : 2 ≤ Fintype.card V) {G : SimpleGraph V}
    (hchi : ((Fintype.card V : ℝ) ^ ((1 / 2 : ℝ) + ε)) ≤ (simpleOrientedChromaticNumber G : ℝ)) :
    (ε / 3) * Real.logb 2 (Fintype.card V) -
        (2 / 3) * Real.logb 2 (Real.logb 2 (Fintype.card V)) -
        Real.logb 2 13 / 3 ≤
      G.maxAverageDegree := by
  set n := Fintype.card V
  have hmad_nonneg : 0 ≤ G.maxAverageDegree := SimpleGraph.maxAverageDegree_nonneg G
  by_cases hn_le9 : n ≤ 9
  · have hlhs_nonpos :
        (ε / 3) * Real.logb 2 (n : ℝ) -
          (2 / 3) * Real.logb 2 (Real.logb 2 (n : ℝ)) - Real.logb 2 13 / 3 ≤ 0 := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn9 : (n : ℝ) ≤ 9 := by exact_mod_cast hn_le9
      have hlog_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
        rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn2
      have hlog_le9 : Real.logb 2 (n : ℝ) ≤ Real.logb 2 9 :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) hn9
      have hloglog_nonneg : 0 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) :=
        Real.logb_nonneg (by norm_num) hlog_ge1
      have h1 : (ε / 3) * Real.logb 2 (n : ℝ) ≤ (1 / 6) * Real.logb 2 9 := by
        nlinarith
      have h2 := logb_two_nine_lt_thirteen
      have h3 := logb_two_thirteen_pos
      linarith
    exact hlhs_nonpos.trans hmad_nonneg
  · have hn_ge10 : 10 ≤ n := by omega
    have hn_real_ge10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge10
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    set d : ℕ := G.degeneracy
    have hd_ge2 : 2 ≤ d := by
      by_contra hlt2
      have hd_le1 : d ≤ 1 := by omega
      have hdeg1 : G.IsSubgraphDegenerate 1 :=
        G.isSubgraphDegenerate_degeneracy_of_finite.mono hd_le1
      have hchi_le3 : (simpleOrientedChromaticNumber G : ℝ) ≤ 3 := by
        exact_mod_cast simpleOrientedChromaticNumber_le_three_of_isSubgraphDegenerate_one hdeg1
      have hpow_gt3 : (3 : ℝ) < (n : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
        calc (3 : ℝ) < Real.sqrt 10 := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
              exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hn_real_ge10
          _ = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (n : ℝ)
          _ ≤ (n : ℝ) ^ ((1 / 2 : ℝ) + ε) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      linarith
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd_ge2
    have hmain := main_oriented_chromatic_bound hd_ge2 G.isSubgraphDegenerate_degeneracy_of_finite
    have hcoeff_le : coeffD d ≤ 13 * (d : ℝ) ^ 2 := by
      rw [coeffD_def]
      have hsqrt_le : Real.sqrt (1 + 9 * (d : ℝ) ^ 2 / 4) ≤ (13 / 6) * (d : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (13 / 6) * (d : ℝ))]
        apply Real.sqrt_le_sqrt
        nlinarith
      nlinarith
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hrpow_split : (n : ℝ) ^ ((1 / 2 : ℝ) + ε) = Real.sqrt (n : ℝ) * (n : ℝ) ^ ε := by
      rw [Real.rpow_add hn_pos, Real.sqrt_eq_rpow]
    have hneps_le : (n : ℝ) ^ ε ≤ 13 * (d : ℝ) ^ 2 * (8 : ℝ) ^ d := by
      have h1 : Real.sqrt (n : ℝ) * (n : ℝ) ^ ε ≤
          Real.sqrt (n : ℝ) * (13 * (d : ℝ) ^ 2 * (8 : ℝ) ^ d) := by
        calc Real.sqrt (n : ℝ) * (n : ℝ) ^ ε
            = (n : ℝ) ^ ((1 / 2 : ℝ) + ε) := hrpow_split.symm
          _ ≤ (simpleOrientedChromaticNumber G : ℝ) := hchi
          _ ≤ coeffD d * (8 : ℝ) ^ d * Real.sqrt (n : ℝ) := hmain
          _ ≤ (13 * (d : ℝ) ^ 2) * (8 : ℝ) ^ d * Real.sqrt (n : ℝ) := by
              have hcoeff_mul : coeffD d * (8 : ℝ) ^ d ≤ (13 * (d : ℝ) ^ 2) * (8 : ℝ) ^ d :=
                mul_le_mul_of_nonneg_right hcoeff_le (by positivity)
              exact mul_le_mul_of_nonneg_right hcoeff_mul hsqrt_pos.le
          _ = Real.sqrt (n : ℝ) * (13 * (d : ℝ) ^ 2 * (8 : ℝ) ^ d) := by ring
      exact le_of_mul_le_mul_left h1 hsqrt_pos
    have hlog_ineq : ε * Real.logb 2 (n : ℝ) ≤
        Real.logb 2 13 + 2 * Real.logb 2 (d : ℝ) + 3 * (d : ℝ) := by
      have hlog_mono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (Real.rpow_pos_of_pos hn_pos ε) hneps_le
      rw [Real.logb_rpow_eq_mul_logb_of_pos hn_pos,
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by norm_num) (by positivity),
        Real.logb_pow, Real.logb_pow] at hlog_mono
      have hlog8 : Real.logb 2 8 = 3 := by
        have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
        rw [h8, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        ring
      rw [hlog8] at hlog_mono
      push_cast at hlog_mono
      linarith
    have hd_ge_rhs :
        (ε / 3) * Real.logb 2 (n : ℝ) -
          (2 / 3) * Real.logb 2 (Real.logb 2 (n : ℝ)) - Real.logb 2 13 / 3 ≤ (d : ℝ) := by
      by_cases hd_large : Real.logb 2 (n : ℝ) ≤ (d : ℝ)
      · have hlogn_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
          rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
          exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
        have hloglog_nonneg : 0 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) :=
          Real.logb_nonneg (by norm_num) hlogn_ge1
        have h13_pos := logb_two_thirteen_pos
        nlinarith
      · have hd_lt_logn : (d : ℝ) < Real.logb 2 (n : ℝ) := lt_of_not_ge hd_large
        have hlogd_le : Real.logb 2 (d : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) hd_lt_logn.le
        linarith
    have hd_le_mad : (d : ℝ) ≤ G.maxAverageDegree := by
      by_contra hmad_lt
      push Not at hmad_lt
      have hd_sub : d = (d - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ d)).symm
      have hmad_lt_cast : G.maxAverageDegree < ((d - 1 : ℕ) : ℝ) + 1 := by
        have hcast : ((d : ℕ) : ℝ) = ((d - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hd_sub
        linarith
      have hdeg_prev : G.IsSubgraphDegenerate (d - 1) :=
        SimpleGraph.isSubgraphDegenerate_of_maxAverageDegree_lt hmad_lt_cast
      have hle_prev : d ≤ d - 1 := hdeg_prev.degeneracy_le
      omega
    exact hd_ge_rhs.trans hd_le_mad

end PhaseTransition

/-! ### 4. Open Conjecture on Exponential Degeneracy Dependence (`paper.tex:880-887`) -/

section OpenConjecture

/-- **Conjecture (`paper.tex:880-887`)**: there exists a constant `c > 0` such that for every
integer `d ≥ 2`, there exist infinitely many `n` and `d`-degenerate simple graphs `G` on `n`
vertices with `χ_o(G) ≥ c * 2 ^ d * √n`. -/
@[expose] def ClowDegenerateOrientedChromaticConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 2 ≤ d → ∀ N : ℕ,
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      N ≤ n ∧ G.IsSubgraphDegenerate d ∧
      c * (2 : ℝ) ^ d * Real.sqrt (n : ℝ) ≤ (simpleOrientedChromaticNumber G : ℝ)

/-- Definitional unfolding of `ClowDegenerateOrientedChromaticConjecture`. -/
lemma clowDegenerateOrientedChromaticConjecture_def :
    ClowDegenerateOrientedChromaticConjecture =
      (∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 2 ≤ d → ∀ N : ℕ,
        ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
          N ≤ n ∧ G.IsSubgraphDegenerate d ∧
          c * (2 : ℝ) ^ d * Real.sqrt (n : ℝ) ≤ (simpleOrientedChromaticNumber G : ℝ)) := rfl

end OpenConjecture

end Papers.arxiv_2607_22915
