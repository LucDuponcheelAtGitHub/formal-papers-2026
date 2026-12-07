module

/- Source paper attribution (adapted work):
   Adapted from Luisa Estrada, Sasha Glendinning, Andrew Nugent
   (https://arxiv.org/abs/2601.07619); copyright (c) 2026 the author(s), CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties. Modifications:
   formalized in Lean 4; no endorsement implied. See README.md. -/

public import Papers.arxiv_2601_07619.NetworkInference

/-!
# Windmill Algorithm Characterization and General Even-Clique Identification

Extends `Papers.arxiv_2601_07619.NetworkInference` for Section 3.5 and Table 2 Row 3 of
Luisa Estrada, Sasha Glendinning, and Andrew Nugent,
*Speaking of Opinions: Comparing Approaches to Modelling Opinion Manipulation*
(`arXiv:2601.07619v1`, `Manuscript.tex`, lines 654–671):

1. General `k ≥ 2` refutation of single-rotation Windmill uniqueness (`complCycleEven k` =
   `K_{2k} \setminus C_{2k}` for `k ≥ 3` and the antipodal matching `K_4 \setminus C_4` for
   `k = 2`): `complCycleEven_ne_top`, `complCycleEven_passes_windmill`,
   `windmillProtocol_complCycleEven_eq_true`.
2. Necessary structural invariants for passing `windmillProtocol k hk` across all simple graphs:
   all antipodal edges must be present (`windmillProtocol_imp_antipodal_adj`), open-half neighbor
   counts balance (`windmillProtocol_card_openHalf_eq`), every vertex has odd degree
   (`windmillProtocol_imp_odd_degree`), and any graph with an even-degree vertex is rejected
   (`windmillProtocol_eq_false_of_even_degree`), yielding an exact characterization on the
   `≤ 1`-missing-edge domain (`windmillProtocol_eq_true_iff_of_atMostOneMissingEdge`).
3. General even-clique identification across all simple graphs via active learning
   (`evenCliqueGeneralProtocol`, `evenCliqueGeneralProtocol_eq_true_iff`,
   `evenCliqueGeneralProtocol_obsCount_le`, `evenCliqueGeneralProtocol_intCount_le`).
-/

public section

namespace Papers.arxiv_2601_07619

open Finset
open scoped Papers.arxiv_2601_07619

section WindmillCharacterization

/-- Complement of the Hamiltonian `2k`-cycle `(0, 1, ..., 2k - 1)` on `Fin (2 * k)`: two vertices
are adjacent iff they are distinct and non-consecutive modulo `2 * k`. For `k = 2` this is the
antipodal 1-regular matching `{(0, 2), (1, 3)}`; for `k = 3` this is `complCycle6`. -/
@[expose] def complCycleEven (k : ℕ) : SimpleGraph (Fin (2 * k)) where
  Adj u v := u ≠ v ∧ ¬ ((v - u).val = 1 ∨ (u - v).val = 1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [or_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `complCycleEven k`. -/
instance instDecidableRelComplCycleEvenAdj (k : ℕ) : DecidableRel (complCycleEven k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ¬ ((v - u).val = 1 ∨ (u - v).val = 1)))

@[simp, grind =] theorem complCycleEven_adj (k : ℕ) (u v : Fin (2 * k)) :
    (complCycleEven k).Adj u v ↔ u ≠ v ∧ ¬ ((v - u).val = 1 ∨ (u - v).val = 1) := .rfl

theorem complCycleEven_three_eq : complCycleEven 3 = complCycle6 := by
  ext u v; revert u v; decide

/-- For every `k ≥ 2`, `complCycleEven k` is not the complete graph (`0` and `1` are
non-adjacent). -/
theorem complCycleEven_ne_top {k : ℕ} (hk : 2 ≤ k) : complCycleEven k ≠ ⊤ := fun h ↦ by
  have : NeZero (2 * k) := ⟨by omega⟩
  have h01_ne : (0 : Fin (2 * k)) ≠ 1 := fun h01 ↦ by
    have := congrArg Fin.val h01
    simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * k)] at this
  have h01 : (complCycleEven k).Adj 0 1 := h ▸ (SimpleGraph.top_adj 0 1).mpr h01_ne
  simp [complCycleEven_adj, Nat.mod_eq_of_lt (by omega : 1 < 2 * k)] at h01

private lemma card_filter_lt_k (k : ℕ) (hk : 0 < k) (r : Fin (2 * k)) :
    #{j : Fin (2 * k) | windmillLabel k r j = true} = k := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have h1 : #{j : Fin (2 * k) | windmillLabel k r j = true} =
      #{x : Fin (2 * k) | x.val < k} :=
    Finset.card_bij (fun v _ ↦ v - r)
      (fun _ hv ↦ mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,
        (windmillLabel_eq_true_iff k r _).mp (mem_filter.mp hv).2⟩))
      (fun _ _ _ _ h ↦ sub_left_injective h)
      (fun x hx ↦ ⟨x + r, mem_filter.mpr ⟨mem_univ _,
        (windmillLabel_eq_true_iff k r _).mpr (by simpa using (mem_filter.mp hx).2)⟩,
        add_sub_cancel_right x r⟩)
  rw [h1]
  refine (Finset.card_bij (fun (x : Fin (2 * k)) _ ↦ x.val)
    (fun _ hx ↦ mem_coe.mpr (mem_range.mpr (mem_filter.mp hx).2))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, (mem_range.mp (mem_coe.mp hm)).trans (by omega)⟩,
      mem_filter.mpr ⟨mem_univ _, mem_range.mp (mem_coe.mp hm)⟩, rfl⟩)).trans
    (Finset.card_range k)

private lemma card_filter_ge_k (k : ℕ) (hk : 0 < k) (r : Fin (2 * k)) :
    #{j : Fin (2 * k) | windmillLabel k r j = false} = k := by
  have hsum : #{j : Fin (2 * k) | windmillLabel k r j = true} +
      #{j : Fin (2 * k) | windmillLabel k r j = false} = 2 * k := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ by
      rw [h1] at h2; cases h2)]
    have huniv : (Finset.univ.filter fun j : Fin (2 * k) ↦ windmillLabel k r j = true) ∪
        (Finset.univ.filter fun j : Fin (2 * k) ↦ windmillLabel k r j = false) = Finset.univ := by
      ext j; simp only [mem_union, mem_filter, mem_univ, true_and]
      cases windmillLabel k r j <;> simp
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hT := card_filter_lt_k k hk r; omega

private lemma complCycleEven_flips_aux {k : ℕ} (hk : 2 ≤ k) (r v : Fin (2 * k)) :
    #{j : Fin (2 * k) | (complCycleEven k).Adj j v ∧ windmillLabel k r j = windmillLabel k r v} <
      #{j : Fin (2 * k) |
        (complCycleEven k).Adj j v ∧ windmillLabel k r j ≠ windmillLabel k r v} := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hnot1 : (1 : Fin (2 * k)) ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * k)] at this
  have hne_p1 : v + 1 ≠ v := fun h ↦ by simp at h
  have hne_m1 : v - 1 ≠ v := fun h ↦ hnot1 (sub_eq_self.mp h)
  have hp1_ne_m1 : v + 1 ≠ v - 1 := fun h ↦ by
    have h2 : (1 + 1 : Fin (2 * k)) = 0 := by
      have := congrArg (· - (v - 1)) h
      rw [sub_self] at this
      simpa [show v + 1 - (v - 1) = (1 + 1 : Fin (2 * k)) by abel] using this
    have hval1 : ((1 : Fin (2 * k))).val = 1 := by
      simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * k)]
    have hval2 : ((1 + 1 : Fin (2 * k))).val = 2 := by
      rw [Fin.val_add, hval1, Nat.mod_eq_of_lt (by omega)]
    have hval0 := congrArg Fin.val h2
    rw [hval2, Fin.val_zero] at hval0
    omega
  have hS_set : (Finset.univ.filter fun j : Fin (2 * k) ↦
        (complCycleEven k).Adj j v ∧ windmillLabel k r j = windmillLabel k r v) =
      ((Finset.univ.filter fun j : Fin (2 * k) ↦ windmillLabel k r j = windmillLabel k r v).erase
        v).filter (fun j ↦ ¬ ((v - j).val = 1 ∨ (j - v).val = 1)) := by
    ext j; simp only [mem_filter, mem_erase, mem_univ, true_and, complCycleEven_adj]
    tauto
  have hD_set : (Finset.univ.filter fun j : Fin (2 * k) ↦
        (complCycleEven k).Adj j v ∧ windmillLabel k r j ≠ windmillLabel k r v) =
      (Finset.univ.filter fun j : Fin (2 * k) ↦ windmillLabel k r j ≠ windmillLabel k r v).filter
        (fun j ↦ ¬ ((v - j).val = 1 ∨ (j - v).val = 1)) := by
    ext j; simp only [mem_filter, mem_univ, true_and, complCycleEven_adj]
    refine ⟨fun ⟨⟨_, hc⟩, hne⟩ ↦ ⟨hne, hc⟩, fun ⟨hne, hc⟩ ↦ ⟨⟨fun hjv ↦ hne (hjv ▸ rfl), hc⟩, hne⟩⟩
  have hval1 : ∀ x : Fin (2 * k), x.val = 1 ↔ x = 1 := fun x ↦
    ⟨fun h ↦ Fin.ext (by simp [h, Nat.mod_eq_of_lt (by omega : 1 < 2 * k)]),
     fun h ↦ by simp [h, Nat.mod_eq_of_lt (by omega : 1 < 2 * k)]⟩
  have hcyc : ∀ j : Fin (2 * k), ((v - j).val = 1 ∨ (j - v).val = 1) ↔
      j = v + 1 ∨ j = v - 1 := fun j ↦ by
    simp only [hval1]
    constructor
    · rintro (h | h)
      · right; exact eq_sub_iff_add_eq.mpr (by rw [← h]; abel)
      · left; exact sub_eq_iff_eq_add'.mp h
    · rintro (rfl | rfl)
      · right; abel
      · left; abel
  let S₀ :=
    (Finset.univ.filter fun j : Fin (2 * k) ↦ windmillLabel k r j = windmillLabel k r v).erase v
  let D₀ := Finset.univ.filter fun j : Fin (2 * k) ↦ windmillLabel k r j ≠ windmillLabel k r v
  have hS₀_card : S₀.card = k - 1 := by
    dsimp only [S₀]
    have hv_mem :
        v ∈ Finset.univ.filter (fun j : Fin (2 * k) ↦ windmillLabel k r j = windmillLabel k r v) :=
      mem_filter.mpr ⟨mem_univ v, rfl⟩
    rw [Finset.card_erase_of_mem hv_mem]
    cases hb : windmillLabel k r v
    · rw [card_filter_ge_k k (by omega) r]
    · rw [card_filter_lt_k k (by omega) r]
  have hD₀_card : D₀.card = k := by
    cases hb : windmillLabel k r v
    · simpa [D₀, hb, Bool.ne_false_iff] using card_filter_lt_k k (by omega) r
    · simpa [D₀, hb, Bool.not_eq_true] using card_filter_ge_k k (by omega) r
  have hp1_mem : v + 1 ∈ S₀ ∨ v + 1 ∈ D₀ := by
    by_cases h : windmillLabel k r (v + 1) = windmillLabel k r v
    · left; exact mem_erase.mpr ⟨hne_p1, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    · right; exact mem_filter.mpr ⟨mem_univ _, h⟩
  have hm1_mem : v - 1 ∈ S₀ ∨ v - 1 ∈ D₀ := by
    by_cases h : windmillLabel k r (v - 1) = windmillLabel k r v
    · left; exact mem_erase.mpr ⟨hne_m1, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    · right; exact mem_filter.mpr ⟨mem_univ _, h⟩
  have hS_sub : (S₀.filter fun j ↦ ¬ (j = v + 1 ∨ j = v - 1)) =
      (S₀.erase (v + 1)).erase (v - 1) := by
    ext j; simp [mem_filter, mem_erase]; tauto
  have hD_sub : (D₀.filter fun j ↦ ¬ (j = v + 1 ∨ j = v - 1)) =
      (D₀.erase (v + 1)).erase (v - 1) := by
    ext j; simp [mem_filter, mem_erase]; tauto
  have hS_eq : (Finset.univ.filter fun j : Fin (2 * k) ↦
      (complCycleEven k).Adj j v ∧ windmillLabel k r j = windmillLabel k r v) =
      (S₀.erase (v + 1)).erase (v - 1) := by
    rw [hS_set, ← hS_sub]; congr 1; ext j; simp [hcyc]
  have hD_eq : (Finset.univ.filter fun j : Fin (2 * k) ↦
      (complCycleEven k).Adj j v ∧ windmillLabel k r j ≠ windmillLabel k r v) =
      (D₀.erase (v + 1)).erase (v - 1) := by
    rw [hD_set, ← hD_sub]; congr 1; ext j; simp [hcyc]
  rw [hS_eq, hD_eq]
  have hatleast1 : windmillLabel k r (v + 1) = windmillLabel k r v ∨
      windmillLabel k r (v - 1) = windmillLabel k r v := by
    have hv1 : ((1 : Fin (2 * k))).val = 1 := (hval1 1).mpr rfl
    have h1v : ((v + 1) - r).val = ((v - r).val + 1) % (2 * k) := by
      rw [show v + 1 - r = (v - r) + 1 by abel, Fin.val_add, hv1]
    simp only [windmillLabel_def, h1v]
    have hvr := (v - r).isLt
    by_cases hlt : (v - r).val < k
    · by_cases htop : (v - r).val + 1 < k
      · left; rw [Nat.mod_eq_of_lt (by omega)]; simp [hlt, htop]
      · right
        have hval : (v - r).val = k - 1 := by omega
        have hmval : (v - 1 - r).val = k - 2 := by
          have hsub : (v - 1 - r) = (v - r) - 1 := by abel
          rw [hsub, Fin.val_sub, hv1, hval]
          rw [show 2 * k - 1 + (k - 1) = (k - 2) + 2 * k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        simp only [hmval, hval]
        simp [show k - 2 < k by omega, show k - 1 < k by omega]
    · by_cases htop : (v - r).val + 1 < 2 * k
      · left; rw [Nat.mod_eq_of_lt htop]; simp [show ¬ (v - r).val < k by omega,
          show ¬ (v - r).val + 1 < k by omega]
      · right
        have hval : (v - r).val = 2 * k - 1 := by omega
        have hmval : (v - 1 - r).val = 2 * k - 2 := by
          have hsub : (v - 1 - r) = (v - r) - 1 := by abel
          rw [hsub, Fin.val_sub, hv1, hval]
          rw [show 2 * k - 1 + (2 * k - 1) = (2 * k - 2) + 2 * k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        simp only [hmval, hval]
        simp [show ¬ (2 * k - 2 < k) by omega, show ¬ (2 * k - 1 < k) by omega]
  have hS_le : ((S₀.erase (v + 1)).erase (v - 1)).card =
      S₀.card - (if v + 1 ∈ S₀ then 1 else 0) - (if v - 1 ∈ S₀ then 1 else 0) := by
    by_cases hp : v + 1 ∈ S₀ <;> by_cases hm : v - 1 ∈ S₀
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp1_ne_m1.symm, hm⟩),
        Finset.card_erase_of_mem hp]; simp [hp, hm]
    · rw [Finset.erase_eq_of_notMem (fun h ↦ hm (Finset.erase_subset _ _ h)),
        Finset.card_erase_of_mem hp]; simp [hp, hm]
    · rw [Finset.erase_eq_of_notMem hp, Finset.card_erase_of_mem hm]; simp [hp, hm]
    · rw [Finset.erase_eq_of_notMem hp, Finset.erase_eq_of_notMem hm]; simp [hp, hm]
  have hD_le : ((D₀.erase (v + 1)).erase (v - 1)).card =
      D₀.card - (if v + 1 ∈ D₀ then 1 else 0) - (if v - 1 ∈ D₀ then 1 else 0) := by
    by_cases hp : v + 1 ∈ D₀ <;> by_cases hm : v - 1 ∈ D₀
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp1_ne_m1.symm, hm⟩),
        Finset.card_erase_of_mem hp]; simp [hp, hm]
    · rw [Finset.erase_eq_of_notMem (fun h ↦ hm (Finset.erase_subset _ _ h)),
        Finset.card_erase_of_mem hp]; simp [hp, hm]
    · rw [Finset.erase_eq_of_notMem hp, Finset.card_erase_of_mem hm]; simp [hp, hm]
    · rw [Finset.erase_eq_of_notMem hp, Finset.erase_eq_of_notMem hm]; simp [hp, hm]
  rw [hS_le, hD_le, hS₀_card, hD₀_card]
  rcases hatleast1 with h | h
  · have hpS : v + 1 ∈ S₀ := mem_erase.mpr ⟨hne_p1, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    have hpD : v + 1 ∉ D₀ := fun hd ↦ (mem_filter.mp hd).2 h
    by_cases hmS : v - 1 ∈ S₀
    · have hmD : v - 1 ∉ D₀ := fun hd ↦ (mem_filter.mp hd).2 (mem_filter.mp (mem_erase.mp hmS).2).2
      simp [hpS, hpD, hmS, hmD]; omega
    · have hmD : v - 1 ∈ D₀ := hm1_mem.resolve_left hmS
      simp [hpS, hpD, hmS, hmD]; omega
  · have hmS : v - 1 ∈ S₀ := mem_erase.mpr ⟨hne_m1, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    have hmD : v - 1 ∉ D₀ := fun hd ↦ (mem_filter.mp hd).2 h
    by_cases hpS : v + 1 ∈ S₀
    · have hpD : v + 1 ∉ D₀ := fun hd ↦ (mem_filter.mp hd).2 (mem_filter.mp (mem_erase.mp hpS).2).2
      simp [hpS, hpD, hmS, hmD]; omega
    · have hpD : v + 1 ∈ D₀ := hp1_mem.resolve_left hpS
      simp [hpS, hpD, hmS, hmD]; omega

/-- **General `k ≥ 2` single-rotation Windmill counterexample**: on `complCycleEven k`
(`K_{2k} \setminus C_{2k}` for `k ≥ 3`, or `K_4 \setminus C_4` for `k = 2`), every vertex flips
its opinion at every rotation `r : Fin (2 * k)` of `windmillLabel k r`. -/
theorem complCycleEven_passes_windmill {k : ℕ} (hk : 2 ≤ k) (r v : Fin (2 * k)) :
    majorityUpdate (complCycleEven k).toDigraph (windmillLabel k r) v =
      !(windmillLabel k r v) := by
  rw [majorityUpdate_def]
  have hlt : #{j : Fin (2 * k) | (complCycleEven k).toDigraph.Adj j v ∧
      windmillLabel k r j = windmillLabel k r v} <
      #{j : Fin (2 * k) | (complCycleEven k).toDigraph.Adj j v ∧
      windmillLabel k r j ≠ windmillLabel k r v} := by
    simpa [SimpleGraph.toDigraph_adj] using complCycleEven_flips_aux hk r v
  split_ifs
  rfl

/-- For every `k ≥ 2`, `windmillProtocol k` returns `true` on the non-clique `complCycleEven k`. -/
theorem windmillProtocol_complCycleEven_eq_true {k : ℕ} (hk : 2 ≤ k) :
    (windmillProtocol k (by omega)).run (majorityUpdate (complCycleEven k).toDigraph) = true :=
  (windmillProtocol_run_eq_true_iff_of_not (k := k) (by omega) (majorityUpdate_not _)).mpr
    fun r ↦ funext (complCycleEven_passes_windmill hk r)

/-- Exact characterization of when a simple graph `G` passes `windmillProtocol k hk`: every
rotation `r` and vertex `v` has strictly more `G`-neighbors in the opposite half of
`windmillLabel k r` than in its own half. -/
theorem windmillProtocol_toDigraph_eq_true_iff {k : ℕ} (hk : 0 < k)
    (G : SimpleGraph (Fin (2 * k))) [DecidableRel G.Adj] :
    (windmillProtocol k hk).run (majorityUpdate G.toDigraph) = true ↔
      ∀ r v : Fin (2 * k),
        #{j : Fin (2 * k) | G.Adj j v ∧ windmillLabel k r j = windmillLabel k r v} <
        #{j : Fin (2 * k) | G.Adj j v ∧ windmillLabel k r j ≠ windmillLabel k r v} := by
  rw [windmillProtocol_run_eq_true_iff_of_not hk (majorityUpdate_not _)]
  constructor
  · intro h r v
    have hv := congrFun (h r) v
    rw [majorityUpdate_def] at hv
    by_cases hlt : #{j : Fin (2 * k) | G.toDigraph.Adj j v ∧
        windmillLabel k r j = windmillLabel k r v} <
        #{j : Fin (2 * k) | G.toDigraph.Adj j v ∧ windmillLabel k r j ≠ windmillLabel k r v}
    · simpa [SimpleGraph.toDigraph_adj] using hlt
    · rw [ite_eq_right hlt] at hv; cases windmillLabel k r v <;> simp at hv
  · intro h r; ext v
    rw [majorityUpdate_def]; simp [SimpleGraph.toDigraph_adj, h r v]

private lemma windmillLabel_self_true (k : ℕ) (hk : 0 < k) (v : Fin (2 * k)) :
    windmillLabel k v v = true := by
  have : NeZero (2 * k) := ⟨by omega⟩
  simp [windmillLabel_def, hk]

private lemma windmillLabel_succ_self_false (k : ℕ) (hk : 0 < k) (v : Fin (2 * k)) :
    windmillLabel k (v + ⟨1, by omega⟩) v = false := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hnz : (⟨1, by omega⟩ : Fin (2 * k)) ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  rw [windmillLabel_eq_false_iff, show v - (v + ⟨1, by omega⟩) = -⟨1, by omega⟩ by abel,
    Fin.val_neg, ite_eq_right hnz]
  simp; omega

private lemma windmillLabel_succ_iff_of_ne {k : ℕ} (hk : 0 < k) (v j : Fin (2 * k))
    (hjv : j ≠ v) (hja : j ≠ v + ⟨k, by omega⟩) :
    windmillLabel k (v + ⟨1, by omega⟩) j = windmillLabel k v j := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have h1 : (j - (v + ⟨1, by omega⟩)).val =
      if (j - v).val = 0 then 2 * k - 1 else (j - v).val - 1 := by
    rw [show j - (v + ⟨1, by omega⟩) = (j - v) - ⟨1, by omega⟩ by abel, Fin.val_sub]
    have hlt := (j - v).isLt
    by_cases h0 : (j - v).val = 0
    · simp only [h0, ↓reduceIte, add_zero]; exact Nat.mod_eq_of_lt (by omega)
    · simp only [h0, ↓reduceIte]
      rw [show 2 * k - 1 + (j - v).val = (j - v).val - 1 + 2 * k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have h0_ne : (j - v).val ≠ 0 := fun h0 ↦ hjv (sub_eq_zero.mp (Fin.ext h0))
  have hk_ne : (j - v).val ≠ k := fun hk0 ↦ hja (sub_eq_iff_eq_add'.mp (Fin.ext hk0))
  simp only [h0_ne, ↓reduceIte] at h1
  simp only [windmillLabel_def, h1]
  by_cases ha : (j - v).val < k
  · simp [ha, show (j - v).val - 1 < k by omega]
  · simp [ha, show ¬ ((j - v).val - 1 < k) by omega]

private lemma windmillLabel_antipodal_values {k : ℕ} (hk : 0 < k) (v : Fin (2 * k)) :
    windmillLabel k v (v + ⟨k, by omega⟩) = false ∧
      windmillLabel k (v + ⟨1, by omega⟩) (v + ⟨k, by omega⟩) = true := by
  have : NeZero (2 * k) := ⟨by omega⟩
  constructor
  · rw [windmillLabel_eq_false_iff, add_sub_cancel_left]
  · rw [windmillLabel_eq_true_iff,
      show v + ⟨k, by omega⟩ - (v + ⟨1, by omega⟩) = ⟨k, by omega⟩ - ⟨1, by omega⟩ by abel,
      Fin.val_sub]
    dsimp only
    rw [show 2 * k - 1 + k = (k - 1) + 2 * k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

private lemma windmill_antipodal_and_half_aux {k : ℕ} (hk : 0 < k)
    {G : SimpleGraph (Fin (2 * k))} [DecidableRel G.Adj]
    (hpass : (windmillProtocol k hk).run (majorityUpdate G.toDigraph) = true)
    (v : Fin (2 * k)) :
    G.Adj v (v + ⟨k, by omega⟩) ∧
      #{j : Fin (2 * k) | (0 < (j - v).val ∧ (j - v).val < k) ∧ G.Adj j v} =
        #{j : Fin (2 * k) | k < (j - v).val ∧ G.Adj j v} := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hbal := (windmillProtocol_toDigraph_eq_true_iff hk G).mp hpass
  have h1 := hbal v v
  have h2 := hbal (v + ⟨1, by omega⟩) v
  let A : Finset (Fin (2 * k)) :=
    Finset.univ.filter fun j ↦ (0 < (j - v).val ∧ (j - v).val < k) ∧ G.Adj j v
  let B : Finset (Fin (2 * k)) :=
    Finset.univ.filter fun j ↦ k < (j - v).val ∧ G.Adj j v
  let c : ℕ := if G.Adj (v + ⟨k, by omega⟩) v then 1 else 0
  have hanti := windmillLabel_antipodal_values hk v
  have hv1 := windmillLabel_self_true k hk v
  have hv2 := windmillLabel_succ_self_false k hk v
  have hS1 : (Finset.univ.filter fun j : Fin (2 * k) ↦
      G.Adj j v ∧ windmillLabel k v j = windmillLabel k v v) = A := by
    ext j; simp only [mem_filter, mem_univ, true_and, hv1, windmillLabel_eq_true_iff, A]
    constructor
    · rintro ⟨hadj, hlt⟩
      have hne : j ≠ v := fun h ↦ G.loopless.irrefl v (h ▸ hadj)
      have hpos : 0 < (j - v).val := Nat.pos_of_ne_zero fun h0 ↦ hne (sub_eq_zero.mp (Fin.ext h0))
      exact ⟨⟨hpos, hlt⟩, hadj⟩
    · rintro ⟨⟨_, hlt⟩, hadj⟩; exact ⟨hadj, hlt⟩
  have hD1_eq : #{j : Fin (2 * k) |
      G.Adj j v ∧ windmillLabel k v j ≠ windmillLabel k v v} = B.card + c := by
    have hD1 : (Finset.univ.filter fun j : Fin (2 * k) ↦
        G.Adj j v ∧ windmillLabel k v j ≠ windmillLabel k v v) =
        if G.Adj (v + ⟨k, by omega⟩) v then insert (v + ⟨k, by omega⟩) B else B := by
      ext j; split_ifs with hadj_ant
      · simp only [mem_filter, mem_insert, mem_univ, true_and, hv1, ne_eq, Bool.not_eq_true,
          windmillLabel_eq_false_iff, B]
        constructor
        · rintro ⟨hadj, hle⟩
          rcases Nat.eq_or_lt_of_le hle with heq | hlt
          · left; exact sub_eq_iff_eq_add'.mp (Fin.ext heq.symm)
          · right; exact ⟨hlt, hadj⟩
        · rintro (rfl | ⟨hlt, hadj⟩)
          · exact ⟨hadj_ant, by simp [add_sub_cancel_left]⟩
          · exact ⟨hadj, hlt.le⟩
      · simp only [mem_filter, mem_univ, true_and, hv1, ne_eq, Bool.not_eq_true,
          windmillLabel_eq_false_iff, B]
        constructor
        · rintro ⟨hadj, hle⟩
          rcases Nat.eq_or_lt_of_le hle with heq | hlt
          · have hj : j = v + ⟨k, by omega⟩ := sub_eq_iff_eq_add'.mp (Fin.ext heq.symm)
            exact absurd (hj ▸ hadj) hadj_ant
          · exact ⟨hlt, hadj⟩
        · rintro ⟨hlt, hadj⟩; exact ⟨hadj, hlt.le⟩
    rw [hD1]; split_ifs with hadj_ant
    · have hnot : v + ⟨k, by omega⟩ ∉ B := fun hm ↦ by
        simp [B, add_sub_cancel_left] at hm
      rw [Finset.card_insert_of_notMem hnot]; simp [c, hadj_ant]
    · simp [c, hadj_ant]
  have hS2 : (Finset.univ.filter fun j : Fin (2 * k) ↦
      G.Adj j v ∧ windmillLabel k (v + ⟨1, by omega⟩) j =
        windmillLabel k (v + ⟨1, by omega⟩) v) = B := by
    ext j; simp only [mem_filter, mem_univ, true_and, hv2, windmillLabel_eq_false_iff, B]
    constructor
    · rintro ⟨hadj, hle⟩
      have hne : j ≠ v := fun h ↦ G.loopless.irrefl v (h ▸ hadj)
      have hja : j ≠ v + ⟨k, by omega⟩ := fun h ↦ by
        have hfalse : windmillLabel k (v + ⟨1, by omega⟩) j = false :=
          (windmillLabel_eq_false_iff _ _ _).mpr hle
        rw [h, hanti.2] at hfalse; cases hfalse
      have heq := windmillLabel_succ_iff_of_ne hk v j hne hja
      have hle' : k ≤ (j - v).val := (windmillLabel_eq_false_iff k v j).mp
        (heq.symm.trans ((windmillLabel_eq_false_iff _ _ _).mpr hle))
      have hk_ne : (j - v).val ≠ k := fun hk0 ↦ hja (sub_eq_iff_eq_add'.mp (Fin.ext hk0))
      exact ⟨lt_of_le_of_ne hle' hk_ne.symm, hadj⟩
    · rintro ⟨hlt, hadj⟩
      have hne : j ≠ v := fun h ↦ G.loopless.irrefl v (h ▸ hadj)
      have hja : j ≠ v + ⟨k, by omega⟩ := fun h ↦ by
        rw [h] at hlt; simp [add_sub_cancel_left] at hlt
      have heq := windmillLabel_succ_iff_of_ne hk v j hne hja
      exact ⟨hadj, (windmillLabel_eq_false_iff _ _ _).mp
        (heq.trans ((windmillLabel_eq_false_iff k v j).mpr hlt.le))⟩
  have hD2_eq : #{j : Fin (2 * k) |
      G.Adj j v ∧ windmillLabel k (v + ⟨1, by omega⟩) j ≠
        windmillLabel k (v + ⟨1, by omega⟩) v} = A.card + c := by
    have hD2 : (Finset.univ.filter fun j : Fin (2 * k) ↦
        G.Adj j v ∧ windmillLabel k (v + ⟨1, by omega⟩) j ≠
          windmillLabel k (v + ⟨1, by omega⟩) v) =
        if G.Adj (v + ⟨k, by omega⟩) v then insert (v + ⟨k, by omega⟩) A else A := by
      ext j; split_ifs with hadj_ant
      · simp only [mem_filter, mem_insert, mem_univ, true_and, hv2, ne_eq, Bool.not_eq_false,
          windmillLabel_eq_true_iff, A]
        constructor
        · rintro ⟨hadj, hlt⟩
          have hne : j ≠ v := fun h ↦ G.loopless.irrefl v (h ▸ hadj)
          by_cases hja : j = v + ⟨k, by omega⟩
          · exact .inl hja
          · right
            have heq := windmillLabel_succ_iff_of_ne hk v j hne hja
            have hlt' : (j - v).val < k := (windmillLabel_eq_true_iff k v j).mp
              (heq.symm.trans ((windmillLabel_eq_true_iff _ _ _).mpr hlt))
            have hpos : 0 < (j - v).val :=
              Nat.pos_of_ne_zero fun h0 ↦ hne (sub_eq_zero.mp (Fin.ext h0))
            exact ⟨⟨hpos, hlt'⟩, hadj⟩
        · rintro (rfl | ⟨⟨hpos, hlt⟩, hadj⟩)
          · exact ⟨hadj_ant, (windmillLabel_eq_true_iff _ _ _).mp hanti.2⟩
          · have hne : j ≠ v := fun h ↦ by simp [h] at hpos
            have hja : j ≠ v + ⟨k, by omega⟩ := fun h ↦ by
              rw [h] at hlt; simp [add_sub_cancel_left] at hlt
            have heq := windmillLabel_succ_iff_of_ne hk v j hne hja
            exact ⟨hadj, (windmillLabel_eq_true_iff _ _ _).mp
              (heq.trans ((windmillLabel_eq_true_iff k v j).mpr hlt))⟩
      · simp only [mem_filter, mem_univ, true_and, hv2, ne_eq, Bool.not_eq_false,
          windmillLabel_eq_true_iff, A]
        constructor
        · rintro ⟨hadj, hlt⟩
          have hne : j ≠ v := fun h ↦ G.loopless.irrefl v (h ▸ hadj)
          have hja : j ≠ v + ⟨k, by omega⟩ := fun h ↦ hadj_ant (h ▸ hadj)
          have heq := windmillLabel_succ_iff_of_ne hk v j hne hja
          have hlt' : (j - v).val < k := (windmillLabel_eq_true_iff k v j).mp
            (heq.symm.trans ((windmillLabel_eq_true_iff _ _ _).mpr hlt))
          have hpos : 0 < (j - v).val :=
            Nat.pos_of_ne_zero fun h0 ↦ hne (sub_eq_zero.mp (Fin.ext h0))
          exact ⟨⟨hpos, hlt'⟩, hadj⟩
        · rintro ⟨⟨hpos, hlt⟩, hadj⟩
          have hne : j ≠ v := fun h ↦ by simp [h] at hpos
          have hja : j ≠ v + ⟨k, by omega⟩ := fun h ↦ hadj_ant (h ▸ hadj)
          have heq := windmillLabel_succ_iff_of_ne hk v j hne hja
          exact ⟨hadj, (windmillLabel_eq_true_iff _ _ _).mp
            (heq.trans ((windmillLabel_eq_true_iff k v j).mpr hlt))⟩
    rw [hD2]; split_ifs with hadj_ant
    · have hnot : v + ⟨k, by omega⟩ ∉ A := fun hm ↦ by
        simp [A, add_sub_cancel_left] at hm
      rw [Finset.card_insert_of_notMem hnot]; simp [c, hadj_ant]
    · simp [c, hadj_ant]
  rw [hS1, hD1_eq] at h1
  rw [hS2, hD2_eq] at h2
  have hc1 : c = 1 := by
    have hc_le : c ≤ 1 := by dsimp [c]; split_ifs <;> omega
    omega
  have heq : A.card = B.card := by omega
  have hadj_ant : G.Adj (v + ⟨k, by omega⟩) v := by
    by_contra hnot; simp [c, hnot] at hc1
  exact ⟨hadj_ant.symm, by convert heq⟩

/-- **Antipodal adjacency necessity**: any simple graph `G` passing `windmillProtocol k hk`
must contain every antipodal edge `s(v, v + k)`. -/
theorem windmillProtocol_imp_antipodal_adj {k : ℕ} (hk : 0 < k)
    {G : SimpleGraph (Fin (2 * k))} [DecidableRel G.Adj]
    (hpass : (windmillProtocol k hk).run (majorityUpdate G.toDigraph) = true)
    (v : Fin (2 * k)) : G.Adj v (v + ⟨k, by omega⟩) :=
  (windmill_antipodal_and_half_aux hk hpass v).1

/-- **Half-circle balance necessity**: any simple graph `G` passing `windmillProtocol k hk`
has equal neighbor counts for every vertex `v` in its two open cyclic halves
`{v + 1, ..., v + k - 1}` and `{v + k + 1, ..., v - 1}`. -/
theorem windmillProtocol_card_openHalf_eq {k : ℕ} (hk : 0 < k)
    {G : SimpleGraph (Fin (2 * k))} [DecidableRel G.Adj]
    (hpass : (windmillProtocol k hk).run (majorityUpdate G.toDigraph) = true)
    (v : Fin (2 * k)) :
    #{j : Fin (2 * k) | (0 < (j - v).val ∧ (j - v).val < k) ∧ G.Adj j v} =
      #{j : Fin (2 * k) | k < (j - v).val ∧ G.Adj j v} :=
  (windmill_antipodal_and_half_aux hk hpass v).2

/-- **Odd-degree necessity**: any simple graph `G` passing `windmillProtocol k hk` has odd degree
at every vertex `v`. -/
theorem windmillProtocol_imp_odd_degree {k : ℕ} (hk : 0 < k)
    {G : SimpleGraph (Fin (2 * k))} [DecidableRel G.Adj]
    (hpass : (windmillProtocol k hk).run (majorityUpdate G.toDigraph) = true)
    (v : Fin (2 * k)) : Odd (G.degree v) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  obtain ⟨hant, heq⟩ := windmill_antipodal_and_half_aux hk hpass v
  let A : Finset (Fin (2 * k)) :=
    Finset.univ.filter fun j ↦ (0 < (j - v).val ∧ (j - v).val < k) ∧ G.Adj j v
  let B : Finset (Fin (2 * k)) :=
    Finset.univ.filter fun j ↦ k < (j - v).val ∧ G.Adj j v
  have hpart : G.neighborFinset v = insert (v + ⟨k, by omega⟩) (A ∪ B) := by
    ext j; simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_union, mem_filter, mem_univ,
      true_and, A, B]
    constructor
    · intro hadj
      have hne : j ≠ v := fun h ↦ G.loopless.irrefl v (h ▸ hadj)
      have hpos : 0 < (j - v).val := Nat.pos_of_ne_zero fun h0 ↦ hne (sub_eq_zero.mp (Fin.ext h0))
      rcases lt_trichotomy (j - v).val k with hlt | heq0 | hgt
      · exact .inr (.inl ⟨⟨hpos, hlt⟩, hadj.symm⟩)
      · exact .inl (sub_eq_iff_eq_add'.mp (Fin.ext heq0))
      · exact .inr (.inr ⟨hgt, hadj.symm⟩)
    · rintro (rfl | ⟨⟨_, _⟩, hadj⟩ | ⟨_, hadj⟩)
      · exact hant
      · exact hadj.symm
      · exact hadj.symm
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ by omega
  have hnot_mem : v + ⟨k, by omega⟩ ∉ A ∪ B := by
    simp [A, B, add_sub_cancel_left]
  rw [← G.card_neighborFinset_eq_degree, hpart, Finset.card_insert_of_notMem hnot_mem,
    Finset.card_union_of_disjoint hdisj, ← heq]
  exact ⟨A.card, by ring⟩

/-- Any simple graph on `Fin (2 * k)` having at least one even-degree vertex is rejected by
`windmillProtocol k hk`. -/
theorem windmillProtocol_eq_false_of_even_degree {k : ℕ} (hk : 0 < k)
    {G : SimpleGraph (Fin (2 * k))} [DecidableRel G.Adj]
    (heven : ∃ v : Fin (2 * k), Even (G.degree v)) :
    (windmillProtocol k hk).run (majorityUpdate G.toDigraph) = false :=
  Bool.eq_false_iff.mpr fun htrue ↦ by
    obtain ⟨v, hv⟩ := heven
    exact (Nat.not_odd_iff_even.mpr hv) (windmillProtocol_imp_odd_degree hk htrue v)

/-- **Exact characterization on the `≤ 1`-missing-edge domain**: among simple graphs missing at
most one edge from `K_{2k}`, `windmillProtocol k hk` returns `true` iff `G = ⊤`. -/
theorem windmillProtocol_eq_true_iff_of_atMostOneMissingEdge {k : ℕ} (hk : 0 < k)
    {G : SimpleGraph (Fin (2 * k))} [DecidableRel G.Adj]
    (hdom : G = ⊤ ∨ ∃ u v : Fin (2 * k), u ≠ v ∧ G = (⊤ : SimpleGraph (Fin (2 * k))).deleteEdges
      {s(u, v)}) :
    (windmillProtocol k hk).run (majorityUpdate G.toDigraph) = true ↔ G = ⊤ := by
  refine ⟨fun hpass ↦ ?_, fun htop ↦ ?_⟩
  · rcases hdom with rfl | ⟨u, v, huv, rfl⟩
    · rfl
    · exfalso
      have hf : (windmillProtocol k hk).run
          (majorityUpdate ((⊤ : SimpleGraph (Fin (2 * k))).deleteEdges {s(u, v)}).toDigraph) =
          false := by
        convert windmillProtocol_deleteEdge_eq_false hk huv
      rw [hpass] at hf; cases hf
  · subst htop; convert windmillProtocol_top_eq_true hk

/-- General active-learning protocol that identifies `K_{2k}` among **all** simple graphs (and
all loopless digraphs) on `Fin (2 * k)` in `O(N^2)` observations and `O(N^3)` interventions. -/
noncomputable def evenCliqueGeneralProtocol (k : ℕ) : ActiveQueryTree (2 * k) Bool :=
  (learnGeneralProtocol (2 * k)).bind fun G ↦
    .done (@decide (G = (⊤ : SimpleGraph (Fin (2 * k))).toDigraph) (Classical.propDecidable _))

/-- **General even-clique characterization across all simple graphs**:
`evenCliqueGeneralProtocol k` returns `true` on `majorityUpdate G.toDigraph` iff `G = ⊤`. -/
theorem evenCliqueGeneralProtocol_eq_true_iff (k : ℕ) (G : SimpleGraph (Fin (2 * k)))
    [DecidableRel G.Adj] :
    (evenCliqueGeneralProtocol k).run (majorityUpdate G.toDigraph) = true ↔ G = ⊤ := by
  rw [evenCliqueGeneralProtocol, ActiveQueryTree.run_bind,
    show (learnGeneralProtocol (2 * k)).run (majorityUpdate G.toDigraph) =
      learnGeneralDigraph (2 * k) (majorityUpdate G.toDigraph) from rfl,
    learnGeneralDigraph_eq (fun v hv ↦ G.loopless.irrefl v hv), ActiveQueryTree.run_done,
    @decide_eq_true_eq _ (Classical.propDecidable _)]
  exact ⟨fun h ↦ SimpleGraph.ext <| funext₂ fun u v ↦ by
    simpa [SimpleGraph.toDigraph_adj] using congrFun (congrFun (congrArg Digraph.Adj h) u) v,
    fun h ↦ h ▸ rfl⟩

/-- Observation budget of `evenCliqueGeneralProtocol k`: at most `2 * (2 * k) ^ 2` observations. -/
theorem evenCliqueGeneralProtocol_obsCount_le (k : ℕ)
    (oracle : (Fin (2 * k) → Bool) → (Fin (2 * k) → Bool)) :
    (evenCliqueGeneralProtocol k).obsCount oracle ≤ 2 * (2 * k) ^ 2 := by
  rw [evenCliqueGeneralProtocol, ActiveQueryTree.obsCount_bind, ActiveQueryTree.obsCount_done,
    add_zero]
  exact learnGeneralObsCount_le (2 * k) oracle

/-- Intervention budget of `evenCliqueGeneralProtocol k`: at most `2 * (2 * k) ^ 3`
interventions. -/
theorem evenCliqueGeneralProtocol_intCount_le (k : ℕ)
    (oracle : (Fin (2 * k) → Bool) → (Fin (2 * k) → Bool)) (init : Fin (2 * k) → Bool) :
    (evenCliqueGeneralProtocol k).intCount oracle init ≤ 2 * (2 * k) ^ 3 := by
  rw [evenCliqueGeneralProtocol, ActiveQueryTree.intCount_bind, ActiveQueryTree.intCount_done,
    add_zero]
  exact learnGeneralIntCount_le (2 * k) oracle init

end WindmillCharacterization

end Papers.arxiv_2601_07619
