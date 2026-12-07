module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Baldassarri, Maike C. de Jongh,
   "Optimal strategies for controlled growth in metastable Kawasaki dynamics", arXiv:2603.18903,
   https://arxiv.org/abs/2603.18903. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2603_18903.IsingKawasaki
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation
import Mathlib.Order.Lattice.Nat

/-!
# Interior Robustness Characterization, `2 × 4` Counterexample, and Microscopic MDP Actions/Rewards

Analyzes the repaired interior version of Lemma 2.1 (`Final_2.0__October_2025_.tex:396-398`) and
formalizes the microscopic Kawasaki MDP action space and rewards (Section 2.2):

1. **Positive interior results**:
   - `isRobust_of_interior_two_by_two`: interior `2 × 2` square clusters are robust (`3 ≤ L`).
   - `one_lt_circumscribingMinSide_of_isRobust`: every robust configuration has
     `1 < circumscribingMinSide L η` when `0 < U < Δ`.
   - `stabilityLevel_le_two_mul_of_interior_minSide_two`: every interior rectangular cluster with
     minimal side length `2` satisfies `V_η ≤ 2U`.
   - `isRobust_iff_of_L_eq_three`: for `L = 3`, `IsRobust U Δ η ↔ IsInteriorRectCluster 3 η ∧
     1 < circumscribingMinSide 3 η`.
2. **Interior `2 × 4` counterexample**:
   - `not_interior_two_by_four_robust`: for every `5 ≤ L`, `0 < U`, and `(3 / 2) * U < Δ < 2 * U`,
     the interior `2 × 4` rectangle `{1, 2} × {1, 2, 3, 4} ⊆ Λ₀` has `V_η ≤ Δ < 2U` (by adding
     one particle at cost `Δ` and rolling the bottom `2 × 1` row around the corner to form the
     `3 × 3` square `{1, 2, 3} × {2, 3, 4}`), so even the interior-restricted version of Lemma 2.1
     is false for `L ≥ 5`.
3. **Microscopic Ising MDP**: `microActionSpace`, `postDecisionConfig`, `microReward1` (`r₁`,
   equation `(2.16)`), and `microReward2` (`r₂`, equation `(2.17)`).
-/

namespace Papers.arxiv_2603_18903

open Finset
open scoped Papers.arxiv_2603_18903

public section

/-! ## 7. Sharp Characterization of Robust Configurations -/

private theorem clusterConnected_symm {L : ℕ} {η : Config L} {x y : Box L}
    (h : ClusterConnected L η x y) : ClusterConnected L η y x := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
      exact Relation.ReflTransGen.head
        ⟨hstep.2.1, hstep.1, by rw [manhattanDist_symm]; exact hstep.2.2⟩ ih

theorem hasUniqueCluster_of_rect {L : ℕ} {η : Config L} {x₀ x₁ y₀ y₁ : ℕ}
    (hx01 : x₀ ≤ x₁) (hx1 : x₁ ≤ L) (hy01 : y₀ ≤ y₁) (hy1 : y₁ ≤ L)
    (hrect : ∀ z : Box L, η z = true ↔
      (x₀ ≤ z.1.val ∧ z.1.val ≤ x₁ ∧ y₀ ≤ z.2.val ∧ z.2.val ≤ y₁)) :
    HasUniqueCluster L η := by
  let p00 : Box L := (⟨x₀, by omega⟩, ⟨y₀, by omega⟩)
  have hp00 : p00 ∈ occupiedSites L η :=
    mem_occupiedSites.mpr ((hrect p00).mpr (by simp [p00]; omega))
  have hto_base : ∀ z ∈ occupiedSites L η, ClusterConnected L η z p00 := by
    intro z hz; have hz_r := (hrect z).mp (mem_occupiedSites.mp hz)
    have hhoriz : ∀ d : ℕ, ∀ a : Fin (L + 1), a.val = x₀ + d → x₀ + d ≤ x₁ →
        ClusterConnected L η (a, z.2) (⟨x₀, by omega⟩, z.2) := by
      intro d; induction d with
      | zero => intro a ha _; rw [show a = ⟨x₀, by omega⟩ from Fin.ext (by omega)]; exact .refl
      | succ d ihd =>
          intro a ha hle; let a' : Fin (L + 1) := ⟨x₀ + d, by omega⟩
          exact Relation.ReflTransGen.head
            ⟨(hrect _).mpr (by simp [ha]; omega), (hrect _).mpr (by simp [a']; omega),
              by simp [manhattanDist_apply, a', ha]⟩ (ihd a' rfl (by omega))
    have hvert : ∀ d : ℕ, ∀ b : Fin (L + 1), b.val = y₀ + d → y₀ + d ≤ y₁ →
        ClusterConnected L η (⟨x₀, by omega⟩, b) p00 := by
      intro d; induction d with
      | zero => intro b hb _; rw [show b = ⟨y₀, by omega⟩ from Fin.ext (by omega)]; exact .refl
      | succ d ihd =>
          intro b hb hle; let b' : Fin (L + 1) := ⟨y₀ + d, by omega⟩
          exact Relation.ReflTransGen.head
            ⟨(hrect _).mpr (by simp [hb]; omega), (hrect _).mpr (by simp [b']; omega),
              by simp [manhattanDist_apply, b', hb]⟩ (ihd b' rfl (by omega))
    exact Relation.ReflTransGen.trans (hhoriz (z.1.val - x₀) z.1 (by omega) (by omega))
      (hvert (z.2.val - y₀) z.2 (by omega) (by omega))
  exact ⟨⟨p00, hp00⟩, fun x hx y hy ↦
    Relation.ReflTransGen.trans (hto_base x hx) (clusterConnected_symm (hto_base y hy))⟩

private theorem card_bondsIn_arith {bh bv nr nc ns : ℕ}
    (h_horiz : bh + nr ≤ ns) (h_vert : bv + nc ≤ ns)
    (hprod : ns ≤ nc * nr) (hcols_le : nc ≤ ns)
    (hpr : 1 ≤ nr) (hpc : 1 ≤ nc) :
    bh + bv ≤
      if ns ≤ 1 then 0 else if ns = 2 then 1 else if ns = 3 then 2
      else if ns = 4 then 4 else if ns = 5 then 5 else 3 * ns := by
  split_ifs with h1 h2 h3 h4 h5
  · omega
  · nlinarith
  · nlinarith
  · nlinarith
  · have hsq : 0 ≤ ((nr : ℤ) - (nc : ℤ)) ^ 2 := sq_nonneg _
    have hprod_z : (5 : ℤ) ≤ (nc : ℤ) * (nr : ℤ) := by
      exact_mod_cast (by omega : 5 ≤ nc * nr)
    have h5_z : (5 : ℤ) ≤ (nr : ℤ) + (nc : ℤ) := by
      rcases le_or_gt ((nr : ℤ) + (nc : ℤ)) 4 with _ | _ <;> nlinarith
    omega
  · omega
private theorem card_bondsIn_le {L : ℕ} (S : Finset (Box L)) :
    (Finset.univ.filter fun b : InteriorBond L ↦ ∀ x ∈ b.1, x ∈ S).card ≤
      if S.card ≤ 1 then 0 else if S.card = 2 then 1 else if S.card = 3 then 2
      else if S.card = 4 then 4 else if S.card = 5 then 5 else 3 * S.card := by
  classical
  let B : Finset (Box L) → Finset (InteriorBond L) :=
    fun T ↦ Finset.univ.filter fun b : InteriorBond L ↦ ∀ x ∈ b.1, x ∈ T
  change (B S).card ≤ _
  let isHoriz : InteriorBond L → Prop := fun b ↦
    Sym2.lift ⟨fun u v ↦ u.2 = v.2, fun _ _ ↦ propext eq_comm⟩ b.1
  have h_horiz_gen : ∀ T : Finset (Box L),
      ((B T).filter isHoriz).card + (T.image fun z ↦ z.2).card ≤ T.card := by
    intro T
    let Bh := (B T).filter isHoriz
    let rowsT := T.image fun z ↦ z.2
    let rightEnd : InteriorBond L → Box L := fun b ↦
      Sym2.lift ⟨fun u v ↦ if u.1.val < v.1.val ∨ (u.1.val = v.1.val ∧ u.2.val ≤ v.2.val)
        then v else u, fun u v ↦ by dsimp only; split_ifs <;> first | rfl | (ext <;> omega)⟩ b.1
    have hmem_T : ∀ b ∈ Bh, rightEnd b ∈ T := by
      intro ⟨e, _⟩ hb; induction e using Sym2.ind with
      | _ u v =>
        have hall := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
        dsimp only [rightEnd, Sym2.lift_mk]; split_ifs
        · exact hall v (Sym2.mem_mk_right _ _)
        · exact hall u (Sym2.mem_mk_left _ _)
    have hinj : Set.InjOn rightEnd Bh := by
      intro ⟨e₁, he₁⟩ hb₁ ⟨e₂, he₂⟩ hb₂ heq
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          rw [isInteriorBond_mk] at he₁ he₂
          have hy1 : u₁.2 = v₁.2 := (Finset.mem_filter.mp hb₁).2
          have hy2 : u₂.2 = v₂.2 := (Finset.mem_filter.mp hb₂).2
          dsimp only [rightEnd, Sym2.lift_mk] at heq
          have hd1 := he₁.2.2; have hd2 := he₂.2.2
          simp only [manhattanDist_apply, hy1, hy2] at hd1 hd2
          apply Subtype.ext; rw [Sym2.eq_iff]
          split_ifs at heq <;> simp only [Prod.ext_iff, Fin.ext_iff] at heq ⊢ <;> omega
    let leftMost : Fin (L + 1) → Box L := fun y ↦
      let Ry := T.filter fun z ↦ z.2 = y
      if h : Ry.Nonempty then
        (⟨(Ry.image fun z ↦ z.1.val).min' (h.image _), by
          rcases Finset.mem_image.mp
            (Finset.min'_mem (Ry.image fun w : Box L ↦ w.1.val) (h.image _)) with ⟨z, _, hzx⟩
          rw [← hzx]; exact z.1.isLt⟩, y)
      else (⟨0, Nat.zero_lt_succ L⟩, y)
    have hleft_mem : ∀ y ∈ rowsT, leftMost y ∈ T := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨z₀, hz₀, rfl⟩
      have hRy : (T.filter fun z ↦ z.2 = z₀.2).Nonempty := ⟨z₀, Finset.mem_filter.mpr ⟨hz₀, rfl⟩⟩
      dsimp only [leftMost]; rw [dite_eq_left hRy]
      rcases Finset.mem_image.mp
        (Finset.min'_mem ((T.filter fun z ↦ z.2 = z₀.2).image fun w : Box L ↦ w.1.val)
          (hRy.image _)) with ⟨z, hz, hzx⟩
      rcases Finset.mem_filter.mp hz with ⟨hzT, hzy⟩
      have hpt : (⟨((T.filter fun z ↦ z.2 = z₀.2).image fun w : Box L ↦ w.1.val).min'
          (hRy.image _), by
        rcases Finset.mem_image.mp
          (Finset.min'_mem ((T.filter fun z ↦ z.2 = z₀.2).image fun w : Box L ↦ w.1.val)
            (hRy.image _)) with ⟨w, _, hwx⟩
        rw [← hwx]; exact w.1.isLt⟩, z₀.2) = z :=
        Prod.ext (Fin.ext hzx.symm) hzy.symm
      rw [hpt]; exact hzT
    have hleft_inj : Set.InjOn leftMost rowsT := by
      intro y₁ hy₁ y₂ hy₂ heq
      rcases Finset.mem_image.mp hy₁ with ⟨z₁, hz₁, rfl⟩
      rcases Finset.mem_image.mp hy₂ with ⟨z₂, hz₂, rfl⟩
      have h1 : (T.filter fun z ↦ z.2 = z₁.2).Nonempty := ⟨z₁, Finset.mem_filter.mpr ⟨hz₁, rfl⟩⟩
      have h2 : (T.filter fun z ↦ z.2 = z₂.2).Nonempty := ⟨z₂, Finset.mem_filter.mpr ⟨hz₂, rfl⟩⟩
      dsimp only [leftMost] at heq; rw [dite_eq_left h1, dite_eq_left h2] at heq
      exact (Prod.ext_iff.mp heq).2
    have hdisj : Disjoint (Bh.image rightEnd) (rowsT.image leftMost) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨⟨e, he⟩, hb, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨y, hy, hly⟩
      rcases Finset.mem_image.mp hy with ⟨z₀, hz₀, rfl⟩
      have hRy : (T.filter fun w ↦ w.2 = z₀.2).Nonempty := ⟨z₀, Finset.mem_filter.mpr ⟨hz₀, rfl⟩⟩
      dsimp only [leftMost] at hly; rw [dite_eq_left hRy] at hly
      induction e using Sym2.ind with
      | _ u v =>
        rw [isInteriorBond_mk] at he
        have hall := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
        have hyv : u.2 = v.2 := (Finset.mem_filter.mp hb).2
        have hd := he.2.2; simp only [manhattanDist_apply, hyv] at hd
        dsimp only [rightEnd, Sym2.lift_mk] at hly
        split_ifs at hly with huv
        · have hu_in : u ∈ T.filter fun w ↦ w.2 = z₀.2 := Finset.mem_filter.mpr
            ⟨hall u (Sym2.mem_mk_left _ _), hyv.trans (congrArg Prod.snd hly).symm⟩
          have hle := Finset.min'_le _ _ (Finset.mem_image_of_mem (fun w : Box L ↦ w.1.val) hu_in)
          have h1 := congrArg (fun p : Box L ↦ p.1.val) hly; dsimp only at h1; omega
        · have hv_in : v ∈ T.filter fun w ↦ w.2 = z₀.2 := Finset.mem_filter.mpr
            ⟨hall v (Sym2.mem_mk_right _ _), hyv.symm.trans (congrArg Prod.snd hly).symm⟩
          have hle := Finset.min'_le _ _ (Finset.mem_image_of_mem (fun w : Box L ↦ w.1.val) hv_in)
          have h1 := congrArg (fun p : Box L ↦ p.1.val) hly; dsimp only at h1; omega
    calc Bh.card + rowsT.card
        = (Bh.image rightEnd).card + (rowsT.image leftMost).card := by
            rw [Finset.card_image_of_injOn hinj, Finset.card_image_of_injOn hleft_inj]
      _ = (Bh.image rightEnd ∪ rowsT.image leftMost).card :=
            (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ T.card := Finset.card_le_card (Finset.union_subset
            (Finset.image_subset_iff.mpr hmem_T) (Finset.image_subset_iff.mpr hleft_mem))
  let B_h := (B S).filter isHoriz
  let B_v := (B S).filter fun b ↦ ¬ isHoriz b
  have hB_split : (B S).card = B_h.card + B_v.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
    congr 1; ext b; by_cases h : isHoriz b <;> simp [h]
  let rows := S.image fun z ↦ z.2
  let cols := S.image fun z ↦ z.1
  have h_horiz : B_h.card + rows.card ≤ S.card := h_horiz_gen S
  have h_vert : B_v.card + cols.card ≤ S.card := by
    let S' := S.image Prod.swap
    let swapBond : InteriorBond L → InteriorBond L := fun b ↦
      ⟨b.1.map Prod.swap, Sym2.recOnSubsingleton b.1 (fun u v h ↦ by
        change IsInteriorBond L s(Prod.swap u, Prod.swap v)
        rw [isInteriorBond_mk] at h ⊢
        simp only [mem_interiorBox, manhattanDist_apply, Prod.fst_swap, Prod.snd_swap] at h ⊢
        omega) b.2⟩
    have hBv_le : B_v.card ≤ ((B S').filter isHoriz).card := by
      refine Finset.card_le_card_of_injOn swapBond ?_ ?_
      · intro ⟨e, he⟩ hb; induction e using Sym2.ind with
        | _ u v =>
          rw [isInteriorBond_mk] at he
          have hall := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
          have hne_y : u.2.val ≠ v.2.val := Fin.val_ne_of_ne (Finset.mem_filter.mp hb).2
          have hd := he.2.2; simp only [manhattanDist_apply] at hd
          dsimp only [B, S', isHoriz, swapBond]
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz ↦ ?_⟩,
              Fin.ext (by change u.1.val = v.1.val; omega)⟩
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact Finset.mem_image_of_mem _ (hall u (Sym2.mem_mk_left _ _))
          · exact Finset.mem_image_of_mem _ (hall v (Sym2.mem_mk_right _ _))
      · intro ⟨e₁, _⟩ _ ⟨e₂, _⟩ _ heq; apply Subtype.ext
        induction e₁ using Sym2.ind with
        | _ u₁ v₁ =>
          induction e₂ using Sym2.ind with
          | _ u₂ v₂ =>
            have h2 := congrArg (Sym2.map Prod.swap) (congrArg Subtype.val heq)
            change Sym2.map Prod.swap (Sym2.map Prod.swap s(u₁, v₁)) =
              Sym2.map Prod.swap (Sym2.map Prod.swap s(u₂, v₂)) at h2
            have hswap_id : (Prod.swap ∘ Prod.swap : Box L → Box L) = id := funext fun _ ↦ rfl
            rw [Sym2.map_map, Sym2.map_map, hswap_id, Sym2.map_id] at h2
            exact h2
    have h := h_horiz_gen S'
    have hS'_card : S'.card = S.card := Finset.card_image_of_injective _ Prod.swap_injective
    have hS'_rows : (S'.image fun z ↦ z.2) = cols := by
      dsimp only [S', cols]; rw [Finset.image_image]; rfl
    rw [hS'_card, hS'_rows] at h; omega
  have hprod : S.card ≤ cols.card * rows.card :=
    (Finset.card_le_card fun z hz ↦ Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz⟩).trans_eq
      (Finset.card_product _ _)
  have hcols_le : cols.card ≤ S.card := Finset.card_image_le
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · have hB0 : B S = ∅ := Finset.eq_empty_of_forall_notMem fun b hb ↦ by
      rcases b with ⟨e, _⟩; induction e using Sym2.ind with
      | _ u _ =>
        have := Finset.card_pos.mpr ⟨u, (Finset.mem_filter.mp hb).2 u (Sym2.mem_mk_left _ _)⟩
        omega
    rw [hB0]; exact Nat.zero_le _
  · have hpr : 1 ≤ rows.card := Finset.card_pos.mpr ((Finset.card_pos.mp hpos).image _)
    have hpc : 1 ≤ cols.card := Finset.card_pos.mpr ((Finset.card_pos.mp hpos).image _)
    rw [hB_split]
    exact card_bondsIn_arith h_horiz h_vert hprod hcols_le hpr hpc
private theorem applyBond_box_swap_apply {L : ℕ} (η : Config L) {x y : Box L}
    (hxy : manhattanDist x y = 1) (hx : η x = true) (hy : η y = false) (z : Box L) :
    applyBond (.box x y hxy) η z = if z = y then true else if z = x then false else η z := by
  by_cases h1 : z = x <;> by_cases h2 : z = y <;> simp_all

private theorem exists_step_left_isolated {U Δ : ℝ} {L : ℕ} (y : Fin (L + 1))
    (hy : 1 ≤ y.val ∧ y.val < L) (x₀ : ℕ) (hx0 : 1 ≤ x₀) (hx0L : x₀ < L)
    (η : Config L) (hp_occ : η (⟨x₀, by omega⟩, y) = true)
    (hq_f : η (⟨x₀ - 1, by omega⟩, y) = false)
    (hq_no_nb : ∀ z ∈ interiorBox L, z ≠ (⟨x₀, by omega⟩, y) →
      manhattanDist (⟨x₀ - 1, by omega⟩, y) z = 1 → η z = false) :
    let p : Box L := (⟨x₀, by omega⟩, y)
    let q : Box L := (⟨x₀ - 1, by omega⟩, y)
    ∃ η₁ : Config L, KawasakiStep η η₁ ∧
      hamiltonian U Δ η₁ =
        hamiltonian U Δ η + U * ((interiorOccupiedNeighbors L η p).card : ℝ) ∧
      η₁ q = true ∧ (interiorOccupiedNeighbors L η₁ q).card = 0 ∧
      ∀ z : Box L, η₁ z = if z = q then true else if z = p then false else η z := by
  let p : Box L := (⟨x₀, by omega⟩, y)
  let q : Box L := (⟨x₀ - 1, by omega⟩, y)
  have hp_int : p ∈ interiorBox L := by simp [mem_interiorBox, p, hy]; omega
  have hadj : manhattanDist p q = 1 := by simp [manhattanDist_apply, p, q]; omega
  have hne : q ≠ p := by simp [Prod.ext_iff, Fin.ext_iff, q, p]; omega
  let b := OrientedBond.box p q hadj
  let η₀ := Function.update η p false
  have hq_f0 : η₀ q = false := by simp only [η₀, Function.update_of_ne hne]; exact hq_f
  have hupd_f : applyBond b η = Function.update η₀ q true := funext fun z ↦ by
    rw [applyBond_box_swap_apply η hadj hp_occ hq_f]
    by_cases h1 : z = q
    · rw [h1]; simp [η₀]
    · by_cases h2 : z = p <;> simp [η₀, h1, h2, hne.symm]
  have hupd := applyBond_box_swap_apply η hadj hp_occ hq_f
  have hH1 : hamiltonian U Δ η₀ =
      hamiltonian U Δ η - Δ + U * ((interiorOccupiedNeighbors L η p).card : ℝ) := by
    simpa [η₀] using hamiltonian_update_interior_false U Δ η hp_int hp_occ
  have hH2 : hamiltonian U Δ (applyBond b η) =
      hamiltonian U Δ η + U * ((interiorOccupiedNeighbors L η p).card : ℝ) := by
    by_cases hq_bd : q ∈ interiorBoundary L
    · rw [hupd_f, hamiltonian_update_boundary_true U Δ η₀ hq_bd hq_f0, hH1]; ring
    · have hq_int : q ∈ interiorBox L := by
        rw [interiorBox_eq_sdiff]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hq_bd⟩
      have hnb_q : (interiorOccupiedNeighbors L η₀ q).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro z hz; simp only [mem_interiorOccupiedNeighbors] at hz
        by_cases h2 : z = p
        · rw [h2] at hz; simp [η₀] at hz
        · have := hq_no_nb z hz.1 h2 hz.2.1; simp [η₀, h2, this] at hz
      rw [hupd_f, hamiltonian_update_interior_true U Δ η₀ hq_int hq_f0, hH1, hnb_q]; ring
  have hq_iso : (interiorOccupiedNeighbors L (applyBond b η) q).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz; simp only [mem_interiorOccupiedNeighbors, b, hupd] at hz
    split_ifs at hz with h1 h2
    · rw [h1] at hz; simp [manhattanDist] at hz
    · simp at hz
    · have := hq_no_nb z hz.1 h2 hz.2.1; simp [this] at hz
  exact ⟨applyBond b η, ⟨b, rfl⟩, hH2, by rw [hupd]; simp [q], hq_iso, hupd⟩

private theorem exists_peel_left_to_exit {U Δ : ℝ} (hU : 0 < U) (hΔ : 0 < Δ)
    {L : ℕ} (y : Fin (L + 1)) (hy : 1 ≤ y.val ∧ y.val < L)
    (x₀ : ℕ) (hx0L : x₀ < L)
    (η : Config L) (hp_occ : η (⟨x₀, by omega⟩, y) = true)
    (h_left_empty : ∀ j : ℕ, ∀ hj : j < x₀, η (⟨j, by omega⟩, y) = false)
    (h_left_no_nb : ∀ j : ℕ, ∀ hj : j < x₀,
      ∀ z ∈ interiorBox L, z ≠ (⟨x₀, by omega⟩, y) → manhattanDist (⟨j, by omega⟩, y) z = 1 →
        η z = false) :
    ∃ η' : Config L, ∃ ω : KawasakiPath η η',
      hamiltonian U Δ η' ≤
        hamiltonian U Δ η + U * ((interiorOccupiedNeighbors L η (⟨x₀, by omega⟩, y)).card : ℝ) - Δ ∧
      pathMaxEnergy U Δ ω ≤
        hamiltonian U Δ η + U * ((interiorOccupiedNeighbors L η (⟨x₀, by omega⟩, y)).card : ℝ) ∧
      η' = fun z ↦ if z = (⟨x₀, by omega⟩, y) then false else η z := by
  induction x₀ generalizing η with
  | zero =>
      let p : Box L := (⟨0, by omega⟩, y)
      let b := OrientedBond.exit p ⟨1, by decide⟩ (Or.inl (by simp [stepZ2, p]))
      have hupd_ite : ∀ z : Box L, applyBond b η z = if z = p then false else η z :=
        fun _ ↦ by rfl
      have hupd : applyBond b η = Function.update η p false :=
        funext fun z ↦ by simp only [hupd_ite, Function.update_apply]
      have hH : hamiltonian U Δ (applyBond b η) = hamiltonian U Δ η - Δ := by
        rw [hupd]; exact hamiltonian_update_boundary_false U Δ η (by simp [p]) hp_occ
      have hnonneg : (0 : ℝ) ≤ U * ((interiorOccupiedNeighbors L η p).card : ℝ) := by positivity
      dsimp only [p] at hnonneg
      refine ⟨applyBond b η, .cons ⟨b, rfl⟩ (.nil _), by linarith, ?_, funext hupd_ite⟩
      change max (hamiltonian U Δ η) (hamiltonian U Δ (applyBond b η)) ≤ _
      rw [hH]; exact max_le (by linarith) (by linarith)
  | succ k ih =>
      let p : Box L := (⟨k + 1, by omega⟩, y)
      let q : Box L := (⟨k, by omega⟩, y)
      have hne : q ≠ p := by simp [Prod.ext_iff, Fin.ext_iff, q, p]
      obtain ⟨η₁, hstep, hH1, hq_occ, hq_iso, hupd⟩ :=
        exists_step_left_isolated (U := U) (Δ := Δ) y hy (k + 1) (by omega) hx0L η hp_occ
          (h_left_empty k (by omega)) (h_left_no_nb k (by omega))
      simp only [Nat.add_sub_cancel] at hq_occ hq_iso hupd
      obtain ⟨η', ω', hH', hmax', hη'_eq⟩ := ih (by omega) η₁ hq_occ
        (fun j hj ↦ by
          have hjq : (⟨j, by omega⟩, y) ≠ q := by simp [Prod.ext_iff, Fin.ext_iff, q]; omega
          have hjp : (⟨j, by omega⟩, y) ≠ p := by simp [Prod.ext_iff, Fin.ext_iff, p]; omega
          rw [hupd, ite_eq_right hjq, ite_eq_right hjp]; exact h_left_empty j (by omega))
        (fun j hj z hz hzq hd ↦ by
          rw [hupd]; split_ifs with h1 h2
          · exact False.elim (hzq h1)
          · rfl
          · exact h_left_no_nb j (by omega) z hz h2 hd)
      rw [hq_iso] at hH' hmax'; simp only [Nat.cast_zero, mul_zero, add_zero] at hH' hmax'
      have hnonneg : (0 : ℝ) ≤ U * ((interiorOccupiedNeighbors L η p).card : ℝ) := by positivity
      dsimp only [p] at hnonneg
      refine ⟨η', .cons hstep ω', by linarith, ?_, ?_⟩
      · simp only [pathMaxEnergy_cons]; exact max_le (by linarith) (by linarith)
      · funext z; change η' z = if z = p then false else η z
        rw [hη'_eq]; dsimp only
        by_cases h1 : z = q
        · rw [ite_eq_left h1, h1, ite_eq_right hne]
          exact (h_left_empty k (by omega)).symm
        · rw [ite_eq_right h1, hupd, ite_eq_right h1]

private theorem mem_interiorBoundary_of_outsideBox {L : ℕ} {x : Box L} {d : Fin 4}
    (hd : outsideBox L (stepZ2 x d)) : x ∈ interiorBoundary L := by
  rw [mem_interiorBoundary]
  have hx1 := Nat.lt_succ_iff.mp x.1.isLt; have hx2 := Nat.lt_succ_iff.mp x.2.isLt
  fin_cases d <;> dsimp only [outsideBox, stepZ2] at hd <;> omega

/-- Any configuration supported on an interior $2 \times 2$ square $[x_0, x_0 + 1] \times
[y_0, y_0 + 1] \subseteq \Lambda_0$ is robust for $L \ge 3$, $U > 0$, and
$\frac{3}{2}U < \Delta < 2U$. -/
theorem isRobust_of_interior_two_by_two
    {L : ℕ} {U Δ : ℝ} (hU : 0 < U)
    (hΔ_low : (3 / 2) * U < Δ) (hΔ_high : Δ < 2 * U)
    {η : Config L} {x₀ y₀ : ℕ} (hx0 : 1 ≤ x₀) (hx1 : x₀ + 1 < L)
    (hy0 : 1 ≤ y₀) (hy1 : y₀ + 1 < L)
    (hrect : ∀ z : Box L, η z = true ↔
      (x₀ ≤ z.1.val ∧ z.1.val ≤ x₀ + 1 ∧ y₀ ≤ z.2.val ∧ z.2.val ≤ y₀ + 1)) :
    IsRobust U Δ η := by
  have hΔ_pos : 0 < Δ := by linarith
  have huniq := hasUniqueCluster_of_rect (by omega) (by omega) (by omega) (by omega) hrect
  have hside := circumscribingMinSide_of_rect (by omega) (by omega) (by omega) (by omega) hrect
  have hside2 : circumscribingMinSide L η = 2 := by rw [hside]; omega
  let p00 : Box L := (⟨x₀, by omega⟩, ⟨y₀, by omega⟩)
  let p10 : Box L := (⟨x₀ + 1, by omega⟩, ⟨y₀, by omega⟩)
  let p01 : Box L := (⟨x₀, by omega⟩, ⟨y₀ + 1, by omega⟩)
  let p11 : Box L := (⟨x₀ + 1, by omega⟩, ⟨y₀ + 1, by omega⟩)
  refine ⟨huniq, Or.inr ⟨le_antisymm ?_ ?_, hside2⟩⟩
  · have hnb_p00 : (interiorOccupiedNeighbors L η p00).card = 2 := by
      have heq : interiorOccupiedNeighbors L η p00 = {p10, p01} := by
        ext z; simp only [mem_interiorOccupiedNeighbors, mem_interiorBox, hrect,
          manhattanDist_apply, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff,
          p00, p10, p01]; omega
      rw [heq, Finset.card_pair (by simp [Prod.ext_iff, Fin.ext_iff, p10, p01])]
    obtain ⟨η₂, ω₂, hH₂, hmax₂, hη₂_eq⟩ := exists_peel_left_to_exit hU hΔ_pos ⟨y₀, by omega⟩
      (by simp; omega) x₀ (by omega) η ((hrect p00).mpr (by simp [p00]))
      (fun j hj ↦ by rw [Bool.eq_false_iff, ne_eq, hrect]; simp; omega)
      (fun j hj z hz hzp0 hd ↦ by
        rw [Bool.eq_false_iff, ne_eq, hrect]; rw [ne_eq] at hzp0
        simp only [manhattanDist_apply, Prod.ext_iff, Fin.ext_iff] at hzp0 hd ⊢; omega)
    have hη₂_char : ∀ z : Box L, η₂ z = true ↔ (z = p10 ∨ z = p01 ∨ z = p11) := by
      intro z; rw [hη₂_eq]; dsimp only
      by_cases hzp0 : z = p00
      · rw [hzp0]; simp [Prod.ext_iff, Fin.ext_iff, p00, p10, p01, p11]
      · rw [ite_eq_right hzp0]; simp only [Prod.ext_iff, Fin.ext_iff, p00] at hzp0
        simp only [hrect, Prod.ext_iff, Fin.ext_iff, p10, p01, p11]; omega
    have hnb_p01 : (interiorOccupiedNeighbors L η₂ p01).card = 1 := by
      have heq : interiorOccupiedNeighbors L η₂ p01 = {p11} := by
        ext z; simp only [mem_interiorOccupiedNeighbors, mem_interiorBox, hη₂_char,
          manhattanDist_apply, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff,
          p01, p10, p11]; omega
      rw [heq, Finset.card_singleton]
    obtain ⟨η₄, ω₄, hH₄, hmax₄, _⟩ := exists_peel_left_to_exit hU hΔ_pos ⟨y₀ + 1, by omega⟩
      (by simp; omega) x₀ (by omega) η₂ ((hη₂_char p01).mpr (Or.inr (Or.inl rfl)))
      (fun j hj ↦ by
        rw [Bool.eq_false_iff, ne_eq, hη₂_char]; simp [Prod.ext_iff, Fin.ext_iff, p10, p01, p11]
        omega)
      (fun j hj z hz hzp1 hd ↦ by
        rw [Bool.eq_false_iff, ne_eq, hη₂_char]; rw [ne_eq] at hzp1
        simp only [manhattanDist_apply, Prod.ext_iff, Fin.ext_iff, p10, p01, p11] at hzp1 hd ⊢
        omega)
    rw [hnb_p00] at hH₂ hmax₂; rw [hnb_p01] at hH₄ hmax₄
    norm_num at hH₂ hmax₂ hH₄ hmax₄
    have hη₄_low : η₄ ∈ lowerEnergySet U Δ η := mem_lowerEnergySet.mpr (by linarith)
    have hmax_full : pathMaxEnergy U Δ (ω₂.append ω₄) ≤ hamiltonian U Δ η + 2 * U := by
      rw [pathMaxEnergy_append]; exact max_le (by linarith) (by linarith)
    exact le_trans (stabilityLevel_le_of_path hη₄_low (ω₂.append ω₄))
      (WithTop.coe_le_coe.mpr (by linarith))
  · rw [le_stabilityLevel_iff]
    intro η' hη' ω; rw [mem_lowerEnergySet] at hη'
    have hcard_η : (occupiedSites L η).card = 4 := by
      let xs : Finset (Fin (L + 1)) := {⟨x₀, by omega⟩, ⟨x₀ + 1, by omega⟩}
      let ys : Finset (Fin (L + 1)) := {⟨y₀, by omega⟩, ⟨y₀ + 1, by omega⟩}
      have heq : occupiedSites L η = xs ×ˢ ys := by
        ext z; simp only [mem_occupiedSites, hrect, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, xs, ys]; omega
      rw [heq, Finset.card_product, Finset.card_pair (by simp [Fin.ext_iff]),
        Finset.card_pair (by simp [Fin.ext_iff])]
    have hbonds_η : (occupiedBonds L η).card = 4 := by
      let bA : InteriorBond L := ⟨s(p00, p10), by simp [p00, p10, manhattanDist_apply]; omega⟩
      let bB : InteriorBond L := ⟨s(p01, p11), by simp [p01, p11, manhattanDist_apply]; omega⟩
      let bC : InteriorBond L := ⟨s(p00, p01), by simp [p00, p01, manhattanDist_apply]; omega⟩
      let bD : InteriorBond L := ⟨s(p10, p11), by simp [p10, p11, manhattanDist_apply]; omega⟩
      let f : ∀ i < 4, InteriorBond L :=
        fun i _ ↦ match i with | 0 => bA | 1 => bB | 2 => bC | _ => bD
      have hcases : ∀ {k : ℕ}, k < 4 → k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := fun hk ↦ by omega
      refine Finset.card_eq_of_bijective f (fun b hb ↦ ?_) (fun i hi ↦ ?_) (fun i j hi hj hij ↦ ?_)
      · rcases b with ⟨e, he_bond⟩; induction e using Sym2.ind with
        | _ u v =>
          have hd := ((isInteriorBond_mk u v).mp he_bond).2.2; simp only [manhattanDist_apply] at hd
          have hu := (hrect u).mp (mem_occupiedBonds.mp hb u (Sym2.mem_mk_left _ _))
          have hv := (hrect v).mp (mem_occupiedBonds.mp hb v (Sym2.mem_mk_right _ _))
          have mk1 {a b : Box L} {ha : IsInteriorBond L s(a, b)} (h1 : a = u) (h2 : b = v) :
              (⟨s(a, b), ha⟩ : InteriorBond L) = ⟨s(u, v), he_bond⟩ :=
            Subtype.ext (by dsimp only; rw [h1, h2])
          have mk2 {a b : Box L} {ha : IsInteriorBond L s(a, b)} (h1 : a = v) (h2 : b = u) :
              (⟨s(a, b), ha⟩ : InteriorBond L) = ⟨s(u, v), he_bond⟩ :=
            Subtype.ext (by dsimp only; rw [h1, h2]; exact Sym2.eq_swap)
          have mkEq {a b : Box L} {ha : IsInteriorBond L s(a, b)}
              (ha1 : a.1.val = u.1.val) (ha2 : a.2.val = u.2.val)
              (hb1 : b.1.val = v.1.val) (hb2 : b.2.val = v.2.val) :
              (⟨s(a, b), ha⟩ : InteriorBond L) = ⟨s(u, v), he_bond⟩ :=
            mk1 (Prod.ext (Fin.ext ha1) (Fin.ext ha2)) (Prod.ext (Fin.ext hb1) (Fin.ext hb2))
          have mkEqSwap {a b : Box L} {ha : IsInteriorBond L s(a, b)}
              (ha1 : a.1.val = v.1.val) (ha2 : a.2.val = v.2.val)
              (hb1 : b.1.val = u.1.val) (hb2 : b.2.val = u.2.val) :
              (⟨s(a, b), ha⟩ : InteriorBond L) = ⟨s(u, v), he_bond⟩ :=
            mk2 (Prod.ext (Fin.ext ha1) (Fin.ext ha2)) (Prod.ext (Fin.ext hb1) (Fin.ext hb2))
          by_cases hy_eq : u.2.val = v.2.val
          · rcases (by omega : u.2.val = y₀ ∨ u.2.val = y₀ + 1) with hy2 | hy2 <;>
              rcases (by omega : (u.1.val = x₀ ∧ v.1.val = x₀ + 1) ∨
                (u.1.val = x₀ + 1 ∧ v.1.val = x₀)) with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
            · exact ⟨0, by omega, mkEq (by dsimp only [p00]; omega) (by dsimp only [p00]; omega)
                (by dsimp only [p10]; omega) (by dsimp only [p10]; omega)⟩
            · exact ⟨0, by omega, mkEqSwap (by dsimp only [p00]; omega) (by dsimp only [p00]; omega)
                (by dsimp only [p10]; omega) (by dsimp only [p10]; omega)⟩
            · exact ⟨1, by omega, mkEq (by dsimp only [p01]; omega) (by dsimp only [p01]; omega)
                (by dsimp only [p11]; omega) (by dsimp only [p11]; omega)⟩
            · exact ⟨1, by omega, mkEqSwap (by dsimp only [p01]; omega) (by dsimp only [p01]; omega)
                (by dsimp only [p11]; omega) (by dsimp only [p11]; omega)⟩
          · have hx_eq : u.1.val = v.1.val := by omega
            rcases (by omega : u.1.val = x₀ ∨ u.1.val = x₀ + 1) with hu1 | hu1 <;>
              rcases (by omega : (u.2.val = y₀ ∧ v.2.val = y₀ + 1) ∨
                (u.2.val = y₀ + 1 ∧ v.2.val = y₀)) with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
            · exact ⟨2, by omega, mkEq (by dsimp only [p00]; omega) (by dsimp only [p00]; omega)
                (by dsimp only [p01]; omega) (by dsimp only [p01]; omega)⟩
            · exact ⟨2, by omega, mkEqSwap (by dsimp only [p00]; omega) (by dsimp only [p00]; omega)
                (by dsimp only [p01]; omega) (by dsimp only [p01]; omega)⟩
            · exact ⟨3, by omega, mkEq (by dsimp only [p10]; omega) (by dsimp only [p10]; omega)
                (by dsimp only [p11]; omega) (by dsimp only [p11]; omega)⟩
            · exact ⟨3, by omega, mkEqSwap (by dsimp only [p10]; omega) (by dsimp only [p10]; omega)
                (by dsimp only [p11]; omega) (by dsimp only [p11]; omega)⟩
      · rcases hcases hi with rfl | rfl | rfl | rfl <;>
          simp only [f, bA, bB, bC, bD, mem_occupiedBonds, Sym2.mem_iff] <;>
          rintro z (rfl | rfl) <;> rw [hrect] <;> simp [p00, p10, p01, p11]
      · rcases hcases hi with rfl | rfl | rfl | rfl <;>
          rcases hcases hj with rfl | rfl | rfl | rfl <;> first | rfl |
          (have hval := congrArg Subtype.val hij; dsimp only [f, bA, bB, bC, bD] at hval
           simp only [Sym2.eq_iff, Prod.ext_iff, Fin.ext_iff, p00, p10, p01, p11] at hval; omega)
    have hH_η : hamiltonian U Δ η = 4 * Δ - 4 * U := by
      rw [hamiltonian_def]; dsimp only; rw [hcard_η, hbonds_η]; norm_num; ring
    let cap : ℕ → ℕ := fun m ↦
      if m ≤ 1 then 0 else if m = 2 then 1 else if m = 3 then 2 else if m = 4 then 4 else 5
    have h_energy_lb : ∀ ζ : Config L, ∀ m : ℕ,
        ((interiorBox L).filter fun x ↦ ζ x = true).card ≤ m → m ≤ 5 →
        Δ * ((occupiedSites L ζ).card : ℝ) - U * (cap m : ℝ) ≤ hamiltonian U Δ ζ := by
      intro ζ m hm hm5
      have hb_eq : occupiedBonds L ζ = Finset.univ.filter fun b : InteriorBond L ↦
          ∀ x ∈ b.1, x ∈ (interiorBox L).filter fun z ↦ ζ z = true := by
        ext ⟨e, he⟩; induction e using Sym2.ind with
        | _ u v =>
          rw [isInteriorBond_mk] at he
          simp only [mem_occupiedBonds, Sym2.mem_iff, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun h z hz ↦ ⟨?_, h z hz⟩, fun h z hz ↦ (h z hz).2⟩
          rcases hz with rfl | rfl <;> tauto
      have hble := card_bondsIn_le ((interiorBox L).filter fun z ↦ ζ z = true)
      rw [← hb_eq] at hble
      have hcap : (occupiedBonds L ζ).card ≤ cap m := by
        dsimp only [cap]; split_ifs at hble ⊢ <;> omega
      have hcap_r : ((occupiedBonds L ζ).card : ℝ) ≤ (cap m : ℝ) := by exact_mod_cast hcap
      rw [hamiltonian_def]; dsimp only; nlinarith
    have hnot_345 : ¬ (3 ≤ (occupiedSites L η').card ∧ (occupiedSites L η').card ≤ 5) := by
      rintro ⟨h3, h5⟩
      have hlb := h_energy_lb η' (occupiedSites L η').card
        (Finset.card_le_card fun z hz ↦ mem_occupiedSites.mpr (Finset.mem_filter.mp hz).2) h5
      rw [hH_η] at hη'
      rcases (by omega : (occupiedSites L η').card = 3 ∨ (occupiedSites L η').card = 4 ∨
        (occupiedSites L η').card = 5) with hc | hc | hc <;>
        (rw [hc] at hlb; dsimp only [cap] at hlb; norm_num at hlb
         linarith only [hΔ_low, hΔ_high, hU, hη', hlb])
    have hnot_int_of_bd : ∀ (x : Box L) (ζ : Config L),
        x ∈ interiorBoundary L → x ∉ (interiorBox L).filter fun z ↦ ζ z = true :=
      fun x ζ hbd hm ↦ by
        have h1' := (Finset.mem_filter.mp hm).1
        rw [interiorBox_eq_sdiff] at h1'; exact (Finset.mem_sdiff.mp h1').2 hbd
    have hexit_45 : ∀ {ζ₁ ζ₂ : Config L} (ω' : KawasakiPath ζ₁ ζ₂),
        (4 ≤ (occupiedSites L ζ₁).card ∧ (occupiedSites L ζ₁).card ≤ 5) →
        ¬ (4 ≤ (occupiedSites L ζ₂).card ∧ (occupiedSites L ζ₂).card ≤ 5) →
        2 * U + (4 * Δ - 4 * U) ≤ pathMaxEnergy U Δ ω' := by
      intro ζ₁ ζ₂ ω' h1 h2
      induction ω' with
      | nil _ => exact False.elim (h2 h1)
      | @cons α β γ hstep ω_tail ih =>
          by_cases hβ : 4 ≤ (occupiedSites L β).card ∧ (occupiedSites L β).card ≤ 5
          · exact le_trans (ih hβ h2) (le_max_right _ _)
          · rcases hstep with ⟨b, rfl⟩; cases b with
            | box x y hxy =>
                by_cases hxy_eq : α x = α y
                · have heq : applyBond (.box x y hxy) α = α := funext fun z ↦ by
                    by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp_all
                  rw [heq] at hβ; exact False.elim (hβ h1)
                · cases hx : α x <;> cases hy : α y <;> simp [hx, hy] at hxy_eq
                  · have hxy' : manhattanDist y x = 1 := by rw [manhattanDist_symm]; exact hxy
                    have heq : applyBond (.box x y hxy) α = applyBond (.box y x hxy') α := by
                      have hne : x ≠ y := by intro h; subst h; simp [manhattanDist] at hxy
                      funext z; by_cases hzx : z = x <;> by_cases hzy : z = y <;>
                        simp [hzx, hzy, hne, hne.symm]
                    rw [heq] at hβ; have := swap_occupiedSites_card α hxy' hy hx; omega
                  · have := swap_occupiedSites_card α hxy hx hy; omega
            | exit x d hd =>
                refine le_trans ?_ (le_max_left _ _)
                by_cases hx : α x = true
                · have hupd_e : applyBond (.exit x d hd) α = Function.update α x false :=
                    funext fun z ↦ by rw [applyBond_exit_apply]; by_cases hzx : z = x <;> simp [hzx]
                  have hcard_er : (occupiedSites L (applyBond (.exit x d hd) α)).card =
                      (occupiedSites L α).card - 1 := by
                    rw [hupd_e, occupiedSites_update_false,
                      Finset.card_erase_of_mem (mem_occupiedSites.mpr hx)]
                  have hα4 : (occupiedSites L α).card = 4 := by omega
                  have hx_nint := hnot_int_of_bd x α (mem_interiorBoundary_of_outsideBox hd)
                  have hint_le3 : ((interiorBox L).filter fun z ↦ α z = true).card ≤ 3 :=
                    (Finset.card_le_card fun z hz ↦ Finset.mem_erase.mpr
                      ⟨fun h ↦ by rw [h] at hz; exact hx_nint hz,
                       mem_occupiedSites.mpr (Finset.mem_filter.mp hz).2⟩
                    ).trans_eq (by rw [Finset.card_erase_of_mem (mem_occupiedSites.mpr hx), hα4])
                  have hlb := h_energy_lb α 3 hint_le3 (by omega)
                  have hα4_r : ((occupiedSites L α).card : ℝ) = 4 := by rw [hα4]; norm_num
                  rw [hα4_r] at hlb; dsimp only [cap] at hlb; norm_num at hlb
                  linarith only [hΔ_low, hΔ_high, hU, hlb]
                · have heq : applyBond (.exit x d hd) α = α := funext fun z ↦ by
                    rw [applyBond_exit_apply]; by_cases hzx : z = x
                    · rw [ite_eq_left hzx, hzx]
                      exact match hval : α x with | false => rfl | true => False.elim (hx hval)
                    · rw [ite_eq_right hzx]
                  rw [heq] at hβ; exact False.elim (hβ h1)
            | entry y d hd =>
                refine le_trans ?_ (le_max_right _ _)
                by_cases hy : α y = true
                · have heq : applyBond (.entry y d hd) α = α := funext fun z ↦ by
                    rw [applyBond_entry_apply]; by_cases hzy : z = y
                    · rw [ite_eq_left hzy, hzy, hy]
                    · rw [ite_eq_right hzy]
                  rw [heq] at hβ; exact False.elim (hβ h1)
                · have hyf : α y = false :=
                    match hval : α y with | false => rfl | true => False.elim (hy hval)
                  have hupd_i : applyBond (.entry y d hd) α = Function.update α y true :=
                    funext fun z ↦ by
                      rw [applyBond_entry_apply]; by_cases hzy : z = y <;> simp [hzy]
                  have hcard_ins : (occupiedSites L (applyBond (.entry y d hd) α)).card =
                      (occupiedSites L α).card + 1 := by
                    rw [hupd_i, occupiedSites_update_true α hyf,
                      Finset.card_insert_of_notMem (by rw [mem_occupiedSites]; exact hy)]
                  have hα5 : (occupiedSites L α).card = 5 := by omega
                  have hy_nint := hnot_int_of_bd y (applyBond (.entry y d hd) α)
                    (mem_interiorBoundary_of_outsideBox hd)
                  have hint_le5 : ((interiorBox L).filter fun z ↦
                      applyBond (.entry y d hd) α z = true).card ≤ 5 :=
                    (Finset.card_le_card fun z hz ↦ by
                      have hzy : z ≠ y := fun h ↦ by rw [h] at hz; exact hy_nint hz
                      have hz_occ := (Finset.mem_filter.mp hz).2
                      rw [applyBond_entry_apply, ite_eq_right hzy] at hz_occ
                      exact mem_occupiedSites.mpr hz_occ).trans_eq hα5
                  have hlb := h_energy_lb (applyBond (.entry y d hd) α) 5 hint_le5 (by omega)
                  have hcard6 : (occupiedSites L (applyBond (.entry y d hd) α)).card = 6 := by omega
                  have hcard6_r : ((occupiedSites L (applyBond (.entry y d hd) α)).card : ℝ) = 6 :=
                    by rw [hcard6]; norm_num
                  rw [hcard6_r] at hlb; dsimp only [cap] at hlb; norm_num at hlb
                  have hstep_le : hamiltonian U Δ (applyBond (.entry y d hd) α) ≤
                      pathMaxEnergy U Δ ω_tail := hamiltonian_left_le_pathMaxEnergy U Δ ω_tail
                  linarith only [hΔ_low, hΔ_high, hU, hlb, hstep_le]
    rw [hH_η]; exact hexit_45 ω (by omega) (by omega)

private def transposeConfig {L : ℕ} (η : Config L) : Config L := fun z ↦ η (z.2, z.1)

@[simp] private theorem transposeConfig_apply {L : ℕ} (η : Config L) (z : Box L) :
    transposeConfig η z = η (z.2, z.1) := rfl

private theorem transposeConfig_transposeConfig {L : ℕ} (η : Config L) :
    transposeConfig (transposeConfig η) = η := rfl

private theorem occupiedSites_card_transposeConfig {L : ℕ} (η : Config L) :
    (occupiedSites L (transposeConfig η)).card = (occupiedSites L η).card := by
  refine Finset.card_bij (fun z _ ↦ (z.2, z.1))
    (fun z hz ↦ mem_occupiedSites.mpr (by simpa using mem_occupiedSites.mp hz))
    (fun a _ b _ h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
    (fun z hz ↦ ⟨(z.2, z.1), mem_occupiedSites.mpr (by simpa using mem_occupiedSites.mp hz), rfl⟩)

private theorem occupiedBonds_card_transposeConfig {L : ℕ} (η : Config L) :
    (occupiedBonds L (transposeConfig η)).card = (occupiedBonds L η).card := by
  let sw : InteriorBond L → InteriorBond L := fun b ↦
    ⟨b.1.map Prod.swap, Sym2.recOnSubsingleton b.1 (fun u v h ↦ by
      change IsInteriorBond L s(Prod.swap u, Prod.swap v)
      rw [isInteriorBond_mk] at h ⊢
      simp only [mem_interiorBox, manhattanDist_apply, Prod.fst_swap, Prod.snd_swap] at h ⊢
      omega) b.2⟩
  have hmem : ∀ {ζ : Config L} {b : InteriorBond L},
      b ∈ occupiedBonds L ζ → sw b ∈ occupiedBonds L (transposeConfig ζ) := by
    intro ζ ⟨e, he⟩ hb; induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_occupiedBonds, sw, Sym2.mem_map, transposeConfig_apply] at hb ⊢
      rintro z ⟨w, hw, rfl⟩; simpa using hb w hw
  have hsw : ∀ b : InteriorBond L, sw (sw b) = b := fun ⟨e, _⟩ ↦ Subtype.ext <| by
    dsimp [sw]; rw [Sym2.map_map]; exact congrFun Sym2.map_id' e
  refine Finset.card_bij (fun b _ ↦ sw b) (fun _ hb ↦ hmem hb)
    (fun a _ b _ h ↦ by simpa [hsw] using congrArg sw h)
    (fun b hb ↦ ⟨sw b, by simpa [transposeConfig_transposeConfig] using hmem hb, hsw b⟩)

private theorem hamiltonian_transposeConfig (U Δ : ℝ) {L : ℕ} (η : Config L) :
    hamiltonian U Δ (transposeConfig η) = hamiltonian U Δ η := by
  simp only [hamiltonian_def, occupiedSites_card_transposeConfig,
    occupiedBonds_card_transposeConfig]

private def swapDir : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩ => ⟨3, by decide⟩
  | ⟨2, _⟩ => ⟨0, by decide⟩
  | ⟨3, _⟩ => ⟨1, by decide⟩

private theorem outsideBox_swap_dir {L : ℕ} {x : Box L} {d : Fin 4}
    (h : outsideBox L (stepZ2 x d)) : outsideBox L (stepZ2 (x.2, x.1) (swapDir d)) := by
  rcases d with ⟨d, hd⟩
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl <;>
    simp only [outsideBox, stepZ2, swapDir] at h ⊢ <;> omega

private def transposeBond {L : ℕ} : OrientedBond L → OrientedBond L
  | .box x y h => .box (x.2, x.1) (y.2, y.1) (by simp only [manhattanDist_apply] at h ⊢; omega)
  | .exit x d h => .exit (x.2, x.1) (swapDir d) (outsideBox_swap_dir h)
  | .entry y d h => .entry (y.2, y.1) (swapDir d) (outsideBox_swap_dir h)

private theorem applyBond_transposeBond {L : ℕ} (b : OrientedBond L) (η : Config L) :
    applyBond (transposeBond b) (transposeConfig η) = transposeConfig (applyBond b η) := by
  funext z
  have sw_eq {u : Box L} : (z = (u.2, u.1)) ↔ ((z.2, z.1) = u) :=
    ⟨fun h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1,
     fun h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1⟩
  cases b <;> simp only [transposeBond, transposeConfig_apply, applyBond_box_apply,
    applyBond_exit_apply, applyBond_entry_apply] <;>
    split_ifs with h1 h2 <;> simp_all

private theorem kawasakiStep_transposeConfig {L : ℕ} {η₁ η₂ : Config L}
    (h : KawasakiStep η₁ η₂) : KawasakiStep (transposeConfig η₁) (transposeConfig η₂) := by
  rcases h with ⟨b, rfl⟩; exact ⟨transposeBond b, (applyBond_transposeBond b η₁).symm⟩

private def transposePath {L : ℕ} {η₁ η₂ : Config L} :
    KawasakiPath η₁ η₂ → KawasakiPath (transposeConfig η₁) (transposeConfig η₂)
  | .nil _ => .nil _
  | .cons h ω => .cons (kawasakiStep_transposeConfig h) (transposePath ω)

private theorem pathMaxEnergy_transposePath (U Δ : ℝ) {L : ℕ} {η₁ η₂ : Config L}
    (ω : KawasakiPath η₁ η₂) :
    pathMaxEnergy U Δ (transposePath ω) = pathMaxEnergy U Δ ω := by
  induction ω with
  | nil _ => simp [transposePath, hamiltonian_transposeConfig]
  | cons h ω ih => simp [transposePath, hamiltonian_transposeConfig, ih]

private theorem withTop_eq_of_forall_coe_le {a b : WithTop ℝ}
    (h : ∀ r : ℝ, (r : WithTop ℝ) ≤ a ↔ (r : WithTop ℝ) ≤ b) : a = b := by
  cases a with
  | top =>
      cases b with
      | top => rfl
      | coe y =>
          have hbad : ((y + 1 : ℝ) : WithTop ℝ) ≤ (y : WithTop ℝ) := (h (y + 1)).mp le_top
          exact absurd (WithTop.coe_le_coe.mp hbad) (by linarith)
  | coe x =>
      cases b with
      | top =>
          have hbad : ((x + 1 : ℝ) : WithTop ℝ) ≤ (x : WithTop ℝ) := (h (x + 1)).mpr le_top
          exact absurd (WithTop.coe_le_coe.mp hbad) (by linarith)
      | coe y =>
          congr 1
          exact le_antisymm (WithTop.coe_le_coe.mp ((h x).mp le_rfl))
            (WithTop.coe_le_coe.mp ((h y).mpr le_rfl))

private theorem stabilityLevel_transposeConfig (U Δ : ℝ) {L : ℕ} (η : Config L) :
    stabilityLevel U Δ (transposeConfig η) = stabilityLevel U Δ η := by
  refine withTop_eq_of_forall_coe_le fun r ↦ ?_
  simp only [le_stabilityLevel_iff, mem_lowerEnergySet, hamiltonian_transposeConfig]
  constructor <;> intro h η' hη' ω
  · have h' := h (transposeConfig η') (by simpa [hamiltonian_transposeConfig] using hη')
      (transposePath ω)
    exact le_trans h' (pathMaxEnergy_transposePath U Δ ω).le
  · have h' := h (transposeConfig η') (by simpa [hamiltonian_transposeConfig] using hη')
      (transposePath ω)
    exact le_trans h' (pathMaxEnergy_transposePath U Δ ω).le

private theorem circumscribingMinSide_transposeConfig {L : ℕ} (η : Config L) :
    circumscribingMinSide L (transposeConfig η) = circumscribingMinSide L η := by
  classical
  rw [circumscribingMinSide_def, circumscribingMinSide_def]
  by_cases hne : (occupiedSites L η).Nonempty
  · have hne' : (occupiedSites L (transposeConfig η)).Nonempty := let ⟨z, hz⟩ := hne
      ⟨(z.2, z.1), mem_occupiedSites.mpr (by simpa using mem_occupiedSites.mp hz)⟩
    rw [dite_eq_left hne', dite_eq_left hne]
    let xs := (occupiedSites L η).image fun z ↦ z.1.val
    let ys := (occupiedSites L η).image fun z ↦ z.2.val
    let xs' := (occupiedSites L (transposeConfig η)).image fun z ↦ z.1.val
    let ys' := (occupiedSites L (transposeConfig η)).image fun z ↦ z.2.val
    have hxs : xs' = ys := by
      ext v; simp only [xs', ys, Finset.mem_image, mem_occupiedSites, transposeConfig_apply]
      exact ⟨fun ⟨z, hz, hv⟩ ↦ ⟨(z.2, z.1), hz, hv⟩, fun ⟨z, hz, hv⟩ ↦ ⟨(z.2, z.1), hz, hv⟩⟩
    have hys : ys' = xs := by
      ext v; simp only [ys', xs, Finset.mem_image, mem_occupiedSites, transposeConfig_apply]
      exact ⟨fun ⟨z, hz, hv⟩ ↦ ⟨(z.2, z.1), hz, hv⟩, fun ⟨z, hz, hv⟩ ↦ ⟨(z.2, z.1), hz, hv⟩⟩
    have hxMin : xs'.min' (hne'.image _) = ys.min' (hne.image _) := le_antisymm
      (Finset.le_min' _ _ _ fun _ hv ↦ Finset.min'_le _ _ (hxs.symm ▸ hv))
      (Finset.le_min' _ _ _ fun _ hv ↦ Finset.min'_le _ _ (hxs ▸ hv))
    have hxMax : xs'.max' (hne'.image _) = ys.max' (hne.image _) := le_antisymm
      (Finset.max'_le _ _ _ fun _ hv ↦ Finset.le_max' _ _ (hxs ▸ hv))
      (Finset.max'_le _ _ _ fun _ hv ↦ Finset.le_max' _ _ (hxs.symm ▸ hv))
    have hyMin : ys'.min' (hne'.image _) = xs.min' (hne.image _) := le_antisymm
      (Finset.le_min' _ _ _ fun _ hv ↦ Finset.min'_le _ _ (hys.symm ▸ hv))
      (Finset.le_min' _ _ _ fun _ hv ↦ Finset.min'_le _ _ (hys ▸ hv))
    have hyMax : ys'.max' (hne'.image _) = xs.max' (hne.image _) := le_antisymm
      (Finset.max'_le _ _ _ fun _ hv ↦ Finset.le_max' _ _ (hys ▸ hv))
      (Finset.max'_le _ _ _ fun _ hv ↦ Finset.le_max' _ _ (hys.symm ▸ hv))
    dsimp only
    change min (xs'.max' (hne'.image _) - xs'.min' (hne'.image _) + 1)
        (ys'.max' (hne'.image _) - ys'.min' (hne'.image _) + 1) =
      min (xs.max' (hne.image _) - xs.min' (hne.image _) + 1)
        (ys.max' (hne.image _) - ys.min' (hne.image _) + 1)
    rw [hxMin, hxMax, hyMin, hyMax]; exact min_comm _ _
  · have hne' : ¬ (occupiedSites L (transposeConfig η)).Nonempty := fun ⟨z, hz⟩ ↦
      hne ⟨(z.2, z.1), mem_occupiedSites.mpr (by simpa using mem_occupiedSites.mp hz)⟩
    rw [dite_eq_right hne', dite_eq_right hne]

private theorem clusterConnected_transposeConfig {L : ℕ} {η : Config L} {x y : Box L}
    (h : ClusterConnected L η x y) :
    ClusterConnected L (transposeConfig η) (x.2, x.1) (y.2, y.1) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
      refine Relation.ReflTransGen.tail ih ⟨hstep.1, hstep.2.1, ?_⟩
      have hd := hstep.2.2; simp only [manhattanDist_apply] at hd ⊢; omega

private theorem hasUniqueCluster_transposeConfig {L : ℕ} (η : Config L) :
    HasUniqueCluster L (transposeConfig η) ↔ HasUniqueCluster L η := by
  constructor <;> rintro ⟨⟨x, hx⟩, hconn⟩ <;>
    refine ⟨⟨(x.2, x.1), mem_occupiedSites.mpr (by simpa using mem_occupiedSites.mp hx)⟩,
      fun u hu v hv ↦ ?_⟩
  · have hc := hconn (u.2, u.1) (mem_occupiedSites.mpr (by simpa using mem_occupiedSites.mp hu))
      (v.2, v.1) (mem_occupiedSites.mpr (by simpa using mem_occupiedSites.mp hv))
    simpa [transposeConfig_transposeConfig] using clusterConnected_transposeConfig hc
  · exact clusterConnected_transposeConfig
      (hconn (u.2, u.1) (mem_occupiedSites.mpr (by simpa using mem_occupiedSites.mp hu))
        (v.2, v.1) (mem_occupiedSites.mpr (by simpa using mem_occupiedSites.mp hv)))

private theorem isRobust_transposeConfig (U Δ : ℝ) {L : ℕ} (η : Config L) :
    IsRobust U Δ (transposeConfig η) ↔ IsRobust U Δ η := by
  simp only [isRobust_def, hasUniqueCluster_transposeConfig, stabilityLevel_transposeConfig,
    circumscribingMinSide_transposeConfig]

private theorem isInteriorRectCluster_transposeConfig {L : ℕ} (η : Config L) :
    IsInteriorRectCluster L (transposeConfig η) ↔ IsInteriorRectCluster L η := by
  simp only [isInteriorRectCluster_iff, transposeConfig_apply]
  constructor <;> rintro ⟨x₀, x₁, y₀, y₁, hx0, hx01, hx1, hy0, hy01, hy1, hrect⟩ <;>
    exact ⟨y₀, y₁, x₀, x₁, hy0, hy01, hy1, hx0, hx01, hx1, fun z ↦ by
      simpa [and_assoc, and_left_comm, and_comm] using hrect (z.2, z.1)⟩

private theorem one_lt_of_xMax_eq_xMin {L : ℕ} {U Δ : ℝ} (hU : 0 < U) (hΔ : U < Δ)
    {η : Config L} (hrob : IsRobust U Δ η)
    (hsub : occupiedSites L η ⊆ interiorBox L)
    (hne : (occupiedSites L η).Nonempty)
    (heq : ((occupiedSites L η).image fun z ↦ z.1.val).max' (hne.image _) =
      ((occupiedSites L η).image fun z ↦ z.1.val).min' (hne.image _)) : False := by
  have hΔ_pos : 0 < Δ := by linarith
  let xs := (occupiedSites L η).image fun z ↦ z.1.val
  let ys := (occupiedSites L η).image fun z ↦ z.2.val
  let x₀ := xs.min' (hne.image _)
  let y₀ := ys.min' (hne.image _)
  have hx_all : ∀ z : Box L, η z = true → z.1.val = x₀ := fun z hz ↦ le_antisymm
    ((Finset.le_max' xs z.1.val (Finset.mem_image_of_mem _ (mem_occupiedSites.mpr hz))).trans_eq
      heq)
    (Finset.min'_le xs z.1.val (Finset.mem_image_of_mem _ (mem_occupiedSites.mpr hz)))
  obtain ⟨p, hp_mem, hp_y⟩ := Finset.mem_image.mp (Finset.min'_mem ys (hne.image _))
  have hp_int := (mem_interiorBox p).mp (hsub hp_mem)
  have hp_occ : η p = true := mem_occupiedSites.mp hp_mem
  have hp_x : p.1.val = x₀ := hx_all p hp_occ
  have hx0_b : 1 ≤ x₀ ∧ x₀ < L := by rw [← hp_x]; exact ⟨hp_int.1, hp_int.2.1⟩
  have hy0_b : 1 ≤ y₀ ∧ y₀ < L := by
    dsimp only [y₀]; rw [← hp_y]; exact ⟨hp_int.2.2.1, hp_int.2.2.2⟩
  have hp_eq : p = (⟨x₀, by omega⟩, ⟨y₀, by omega⟩) := Prod.ext (Fin.ext hp_x) (Fin.ext hp_y)
  have hnb_le : (interiorOccupiedNeighbors L η p).card ≤ 1 := by
    let pUp : Box L := (⟨x₀, by omega⟩, ⟨y₀ + 1, by omega⟩)
    refine (Finset.card_le_card (t := {pUp}) fun z hz ↦ ?_).trans_eq (Finset.card_singleton pUp)
    rw [mem_interiorOccupiedNeighbors] at hz
    have hzx : z.1.val = x₀ := hx_all z hz.2.2
    have hzy_ge : y₀ ≤ z.2.val :=
      Finset.min'_le ys _ (Finset.mem_image_of_mem _ (mem_occupiedSites.mpr hz.2.2))
    have hdist := hz.2.1
    rw [hp_eq, manhattanDist_apply] at hdist; dsimp only at hdist
    simp only [Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, pUp]; omega
  have hpeel := exists_peel_left_to_exit hU hΔ_pos ⟨y₀, by omega⟩ (by simp; omega) x₀
    (by omega) η (by rw [← hp_eq]; exact hp_occ)
    (fun j hj ↦ by
      rw [Bool.eq_false_iff]; intro hocc
      have := hx_all _ hocc; dsimp only at this; omega)
    (fun j hj z hz hzp hd ↦ by
      rw [Bool.eq_false_iff]; intro hocc
      have hzx : z.1.val = x₀ := hx_all z hocc
      simp only [manhattanDist_apply] at hd
      change Int.natAbs ((j : ℤ) - z.1.val) + Int.natAbs ((y₀ : ℤ) - z.2.val) = 1 at hd
      apply hzp; exact Prod.ext (Fin.ext hzx) (Fin.ext (by change z.2.val = y₀; omega)))
  obtain ⟨η', ω, hH', hmax', _⟩ := hpeel
  rw [← hp_eq] at hH' hmax'
  have hnb_r : ((interiorOccupiedNeighbors L η p).card : ℝ) ≤ 1 := by exact_mod_cast hnb_le
  have hlow : η' ∈ lowerEnergySet U Δ η := mem_lowerEnergySet.mpr (by nlinarith)
  have hstab := stabilityLevel_le_of_path hlow ω
  have h2U : ((2 * U : ℝ) : WithTop ℝ) ≤ stabilityLevel U Δ η :=
    hrob.2.elim le_of_lt fun h ↦ h.1.ge
  have hcmp := WithTop.coe_le_coe.mp (le_trans h2U hstab); nlinarith

/-- Every robust configuration has circumscribing minimal side length strictly greater than `1`
when `U > 0` and `U < Δ` (in particular under `3 / 2 * U < Δ < 2 * U`). -/
theorem one_lt_circumscribingMinSide_of_isRobust
    {L : ℕ} {U Δ : ℝ} (hU : 0 < U) (hΔ : U < Δ)
    {η : Config L} (hrob : IsRobust U Δ η) :
    1 < circumscribingMinSide L η := by
  by_contra hle; have hle1 : circumscribingMinSide L η ≤ 1 := by omega
  have hne : (occupiedSites L η).Nonempty := hrob.1.1
  have hsub := isRobust_subset_interiorBox hU (by linarith) hrob
  let xs := (occupiedSites L η).image fun z ↦ z.1.val
  let ys := (occupiedSites L η).image fun z ↦ z.2.val
  rw [circumscribingMinSide_def, dite_eq_left hne] at hle1; dsimp only at hle1
  change min (xs.max' (hne.image _) - xs.min' (hne.image _) + 1)
    (ys.max' (hne.image _) - ys.min' (hne.image _) + 1) ≤ 1 at hle1
  have hx_le : xs.min' (hne.image _) ≤ xs.max' (hne.image _) :=
    Finset.min'_le _ _ (Finset.max'_mem xs (hne.image _))
  have hy_le : ys.min' (hne.image _) ≤ ys.max' (hne.image _) :=
    Finset.min'_le _ _ (Finset.max'_mem ys (hne.image _))
  rcases (by omega : xs.max' (hne.image _) = xs.min' (hne.image _) ∨
      ys.max' (hne.image _) = ys.min' (hne.image _)) with hxeq | hyeq
  · exact one_lt_of_xMax_eq_xMin hU hΔ hrob hsub hne hxeq
  · have hrob' := (isRobust_transposeConfig U Δ η).mpr hrob
    have hne' : (occupiedSites L (transposeConfig η)).Nonempty := hrob'.1.1
    have hsub' := isRobust_subset_interiorBox hU (by linarith) hrob'
    have hx_eq' : ((occupiedSites L (transposeConfig η)).image fun z ↦ z.1.val) = ys := by
      ext v; simp only [Finset.mem_image, mem_occupiedSites, transposeConfig_apply, ys]
      exact ⟨fun ⟨z, hz, hv⟩ ↦ ⟨(z.2, z.1), hz, hv⟩, fun ⟨z, hz, hv⟩ ↦ ⟨(z.2, z.1), hz, hv⟩⟩
    have hxeq' : ((occupiedSites L (transposeConfig η)).image fun z ↦ z.1.val).max' (hne'.image _) =
        ((occupiedSites L (transposeConfig η)).image fun z ↦ z.1.val).min' (hne'.image _) := by
      simp only [hx_eq']; exact hyeq
    exact one_lt_of_xMax_eq_xMin hU hΔ hrob' hsub' hne' hxeq'

private theorem stabilityLevel_le_two_mul_of_width_two
    {L : ℕ} {U Δ : ℝ} (hU : 0 < U)
    (hΔ_low : (3 / 2) * U < Δ) (hΔ_high : Δ < 2 * U)
    {η : Config L} {x₀ y₀ y₁ : ℕ}
    (hx0 : 1 ≤ x₀) (hx1 : x₀ + 1 < L) (hy0 : 1 ≤ y₀) (hy01 : y₀ < y₁) (hy1 : y₁ < L)
    (hrect : ∀ z : Box L, η z = true ↔
      (x₀ ≤ z.1.val ∧ z.1.val ≤ x₀ + 1 ∧ y₀ ≤ z.2.val ∧ z.2.val ≤ y₁)) :
    stabilityLevel U Δ η ≤ ((2 * U : ℝ) : WithTop ℝ) := by
  have hΔ_pos : 0 < Δ := by linarith
  let p00 : Box L := (⟨x₀, by omega⟩, ⟨y₀, by omega⟩)
  let p10 : Box L := (⟨x₀ + 1, by omega⟩, ⟨y₀, by omega⟩)
  let p01 : Box L := (⟨x₀, by omega⟩, ⟨y₀ + 1, by omega⟩)
  have hnb_p00 : (interiorOccupiedNeighbors L η p00).card = 2 := by
    have heq : interiorOccupiedNeighbors L η p00 = {p10, p01} := by
      ext z; simp only [mem_interiorOccupiedNeighbors, mem_interiorBox, hrect,
        manhattanDist_apply, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff,
        p00, p10, p01]; omega
    rw [heq, Finset.card_pair (by simp [Prod.ext_iff, Fin.ext_iff, p10, p01])]
  obtain ⟨η₂, ω₂, hH₂, hmax₂, hη₂_eq⟩ := exists_peel_left_to_exit hU hΔ_pos ⟨y₀, by omega⟩
    (by simp; omega) x₀ (by omega) η ((hrect p00).mpr (by simp [p00]; omega))
    (fun j hj ↦ by rw [Bool.eq_false_iff, ne_eq, hrect]; simp; omega)
    (fun j hj z hz hzp0 hd ↦ by
      rw [Bool.eq_false_iff, ne_eq, hrect]; rw [ne_eq] at hzp0
      simp only [manhattanDist_apply, Prod.ext_iff, Fin.ext_iff] at hzp0 hd ⊢; omega)
  have hη₂_char : ∀ z : Box L, η₂ z = true ↔
      (z ≠ p00 ∧ x₀ ≤ z.1.val ∧ z.1.val ≤ x₀ + 1 ∧ y₀ ≤ z.2.val ∧ z.2.val ≤ y₁) := by
    intro z; rw [hη₂_eq]; dsimp only; split_ifs with h <;> simp [p00, h, hrect]
  have hnb_p10 : (interiorOccupiedNeighbors L (transposeConfig η₂)
      (⟨y₀, by omega⟩, ⟨x₀ + 1, by omega⟩)).card = 1 := by
    have heq : interiorOccupiedNeighbors L (transposeConfig η₂)
        (⟨y₀, by omega⟩, ⟨x₀ + 1, by omega⟩) = {(⟨y₀ + 1, by omega⟩, ⟨x₀ + 1, by omega⟩)} := by
      ext z; simp only [mem_interiorOccupiedNeighbors, mem_interiorBox, transposeConfig_apply,
        hη₂_char, manhattanDist_apply, Finset.mem_singleton, ne_eq, Prod.ext_iff, Fin.ext_iff,
        p00]; omega
    rw [heq, Finset.card_singleton]
  obtain ⟨η₄t, ω₄t, hH₄, hmax₄, _⟩ := exists_peel_left_to_exit hU hΔ_pos ⟨x₀ + 1, by omega⟩
    (by simp; omega) y₀ (by omega) (transposeConfig η₂)
    (by simpa [transposeConfig_apply] using
      ((hη₂_char p10).mpr ⟨by simp [Prod.ext_iff, Fin.ext_iff, p10, p00], by simp [p10]; omega⟩))
    (fun j hj ↦ by
      rw [Bool.eq_false_iff, ne_eq, transposeConfig_apply, hη₂_char]; dsimp only; omega)
    (fun j hj z hz hzp1 hd ↦ by
      rw [Bool.eq_false_iff]; intro h0; rw [transposeConfig_apply, hη₂_char] at h0
      simp only [manhattanDist_apply] at hd
      change Int.natAbs ((j : ℤ) - z.1.val) + Int.natAbs (((x₀ + 1 : ℕ) : ℤ) - z.2.val) = 1 at hd
      have hzp1' : ¬ (z.1.val = y₀ ∧ z.2.val = x₀ + 1) := fun ⟨ha, hb⟩ ↦
        hzp1 (Prod.ext (Fin.ext ha) (Fin.ext hb))
      dsimp only at h0; omega)
  rw [hnb_p00] at hH₂ hmax₂; rw [hnb_p10, hamiltonian_transposeConfig] at hH₄ hmax₄
  norm_num at hH₂ hmax₂ hH₄ hmax₄
  let η₄ := transposeConfig η₄t
  have hη₄_low : η₄ ∈ lowerEnergySet U Δ η :=
    mem_lowerEnergySet.mpr (by rw [hamiltonian_transposeConfig]; linarith)
  have hwalk4 : ∃ ω₄ : KawasakiPath η₂ η₄, pathMaxEnergy U Δ ω₄ = pathMaxEnergy U Δ ω₄t := by
    have h : ∃ ω₄ : KawasakiPath (transposeConfig (transposeConfig η₂)) η₄,
        pathMaxEnergy U Δ ω₄ = pathMaxEnergy U Δ ω₄t :=
      ⟨transposePath ω₄t, pathMaxEnergy_transposePath U Δ ω₄t⟩
    rwa [transposeConfig_transposeConfig η₂] at h
  obtain ⟨ω₄, hmax₄'⟩ := hwalk4
  have hmax_full : pathMaxEnergy U Δ (ω₂.append ω₄) ≤ hamiltonian U Δ η + 2 * U := by
    rw [pathMaxEnergy_append, hmax₄']; exact max_le (by linarith) (by linarith)
  exact le_trans (stabilityLevel_le_of_path hη₄_low (ω₂.append ω₄))
    (WithTop.coe_le_coe.mpr (by linarith))

/-- Every interior rectangular cluster with minimal side length `2` satisfies `V_η ≤ 2U` for
`L ≥ 3`, `U > 0`, and `3 / 2 * U < Δ < 2U`. -/
theorem stabilityLevel_le_two_mul_of_interior_minSide_two
    {L : ℕ} {U Δ : ℝ} (hU : 0 < U)
    (hΔ_low : (3 / 2) * U < Δ) (hΔ_high : Δ < 2 * U)
    {η : Config L} (hrect : IsInteriorRectCluster L η)
    (hside : circumscribingMinSide L η = 2) :
    stabilityLevel U Δ η ≤ ((2 * U : ℝ) : WithTop ℝ) := by
  obtain ⟨x₀, x₁, y₀, y₁, hx0, hx01, hx1, hy0, hy01, hy1, hchar⟩ :=
    (isInteriorRectCluster_iff L η).mp hrect
  have hmin := circumscribingMinSide_of_rect hx01 (by omega) hy01 (by omega) hchar
  rw [hmin] at hside
  rcases (by omega : (x₁ = x₀ + 1 ∧ y₀ < y₁) ∨ (y₁ = y₀ + 1 ∧ x₀ < x₁)) with
    ⟨rfl, hy01'⟩ | ⟨rfl, hx01'⟩
  · exact stabilityLevel_le_two_mul_of_width_two hU hΔ_low hΔ_high hx0 hx1 hy0 hy01' hy1 hchar
  · rw [← stabilityLevel_transposeConfig U Δ η]
    exact stabilityLevel_le_two_mul_of_width_two hU hΔ_low hΔ_high hy0 hy1 hx0 hx01' hx1
      (fun z ↦ by simp only [transposeConfig_apply, hchar]; omega)

private theorem not_robust_peel_left_three {U Δ : ℝ} (hU : 0 < U) (hΔ : U < Δ)
    {η : Config 3} (hrob : IsRobust U Δ η) (hsub : occupiedSites 3 η ⊆ interiorBox 3)
    {y : ℕ} (hy : y = 1 ∨ y = 2) (hocc : η (⟨1, by decide⟩, ⟨y, by omega⟩) = true)
    (hnb : (interiorOccupiedNeighbors 3 η (⟨1, by decide⟩, ⟨y, by omega⟩)).card ≤ 1) :
    False := by
  have hpeel := exists_peel_left_to_exit hU (by linarith : 0 < Δ) ⟨y, by omega⟩ (by simp; omega) 1
    (by omega) η hocc
    (fun j hj ↦ by
      rw [Bool.eq_false_iff]; intro h0
      have := (mem_interiorBox _).mp (hsub (mem_occupiedSites.mpr h0))
      dsimp only at this; omega)
    (fun j hj z hz hzp hd ↦ by
      rw [Bool.eq_false_iff]; intro h0
      have hz_int := (mem_interiorBox z).mp hz
      simp only [manhattanDist_apply, ne_eq, Prod.ext_iff, Fin.ext_iff] at hzp hd; omega)
  obtain ⟨η', ω, hH', hmax', _⟩ := hpeel
  have hnb_r : ((interiorOccupiedNeighbors 3 η (⟨1, by decide⟩, ⟨y, by omega⟩)).card : ℝ) ≤ 1 :=
    by exact_mod_cast hnb
  have hlow : η' ∈ lowerEnergySet U Δ η := mem_lowerEnergySet.mpr (by nlinarith)
  have hstab := stabilityLevel_le_of_path hlow ω
  have h2U : ((2 * U : ℝ) : WithTop ℝ) ≤ stabilityLevel U Δ η :=
    hrob.2.elim le_of_lt fun h ↦ h.1.ge
  have hcmp := WithTop.coe_le_coe.mp (le_trans h2U hstab); nlinarith

/-- For `L = 3`, `IsRobust U Δ η` is equivalent to `η` being an interior rectangular cluster with
minimal side length greater than `1` (necessarily `{1, 2} × {1, 2}`). -/
theorem isRobust_iff_of_L_eq_three
    {U Δ : ℝ} (hU : 0 < U) (hΔ_low : (3 / 2) * U < Δ) (hΔ_high : Δ < 2 * U)
    (η : Config 3) :
    IsRobust U Δ η ↔ IsInteriorRectCluster 3 η ∧ 1 < circumscribingMinSide 3 η := by
  have hΔ_pos : 0 < Δ := by linarith
  have hΔ_gt : U < Δ := by linarith
  constructor
  · intro hrob
    have hsub := isRobust_subset_interiorBox hU hΔ_pos hrob
    have hside := one_lt_circumscribingMinSide_of_isRobust hU hΔ_gt hrob
    have hne : (occupiedSites 3 η).Nonempty := hrob.1.1
    let ys := (occupiedSites 3 η).image fun z ↦ z.2.val
    have hy1_mem : ys.min' (hne.image _) = 1 := by
      have h1 : ys.min' (hne.image _) ∈ ys := Finset.min'_mem ys (hne.image _)
      have h2 : ys.max' (hne.image _) ∈ ys := Finset.max'_mem ys (hne.image _)
      rcases Finset.mem_image.mp h1 with ⟨z1, hz1, _⟩
      rcases Finset.mem_image.mp h2 with ⟨z2, hz2, _⟩
      have hz1i := (mem_interiorBox z1).mp (hsub hz1)
      have hz2i := (mem_interiorBox z2).mp (hsub hz2)
      have hs : 1 < ys.max' (hne.image _) - ys.min' (hne.image _) + 1 := by
        have := hside; rw [circumscribingMinSide_def, dite_eq_left hne] at this
        exact (lt_min_iff.mp this).2
      omega
    have hy1_ex : ∃ x : Fin 4, η (x, ⟨1, by decide⟩) = true ∧ (x.val = 1 ∨ x.val = 2) := by
      have h1 : 1 ∈ ys := hy1_mem ▸ Finset.min'_mem ys (hne.image _)
      rcases Finset.mem_image.mp h1 with ⟨z, hz, hzy⟩
      have hzi := (mem_interiorBox z).mp (hsub hz)
      have hz_occ : η z = true := mem_occupiedSites.mp hz
      exact ⟨z.1, by rwa [show (z.1, ⟨1, by decide⟩) = z from Prod.ext rfl (Fin.ext hzy.symm)],
        by omega⟩
    have not_rob_y1 {x : ℕ} (hx : x = 1 ∨ x = 2)
        (hocc : η (⟨x, by omega⟩, ⟨1, by decide⟩) = true)
        (hnb : (interiorOccupiedNeighbors 3 η (⟨x, by omega⟩, ⟨1, by decide⟩)).card ≤ 1) :
        False := by
      have hrob_t : IsRobust U Δ (transposeConfig η) := (isRobust_transposeConfig U Δ η).mpr hrob
      have hsub_t := isRobust_subset_interiorBox hU hΔ_pos hrob_t
      refine not_robust_peel_left_three hU hΔ_gt hrob_t hsub_t hx (by simpa using hocc) ?_
      have hnb_eq : (interiorOccupiedNeighbors 3 (transposeConfig η)
          (⟨1, by decide⟩, ⟨x, by omega⟩)).card =
          (interiorOccupiedNeighbors 3 η (⟨x, by omega⟩, ⟨1, by decide⟩)).card := by
        refine Finset.card_bij (fun z _ ↦ (z.2, z.1))
          (fun z hz ↦ by
            rw [mem_interiorOccupiedNeighbors] at hz ⊢
            have hz1 := (mem_interiorBox z).mp hz.1; have hd := hz.2.1
            simp only [manhattanDist_apply, mem_interiorBox] at hd ⊢
            exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, hz.2.2⟩)
          (fun a _ b _ h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
          (fun z hz ↦ ⟨(z.2, z.1), by
            rw [mem_interiorOccupiedNeighbors] at hz ⊢
            have hz1 := (mem_interiorBox z).mp hz.1; have hd := hz.2.1
            simp only [manhattanDist_apply, mem_interiorBox, transposeConfig_apply] at hd ⊢
            exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, hz.2.2⟩, rfl⟩)
      omega
    have hcard_nb_le {p q : Box 3} (hq : η q = false)
        (hq_in : q ∈ interiorBox 3) (hp_in : p ∈ interiorBox 3) (hdist : manhattanDist p q = 1) :
        (interiorOccupiedNeighbors 3 η p).card ≤ 1 := by
      let r1 : Box 3 := (⟨3 - p.1.val, by omega⟩, ⟨p.2.val, p.2.isLt⟩)
      let r2 : Box 3 := (⟨p.1.val, p.1.isLt⟩, ⟨3 - p.2.val, by omega⟩)
      have hp1 := (mem_interiorBox p).mp hp_in; have hq1 := (mem_interiorBox q).mp hq_in
      have hsub1 : interiorOccupiedNeighbors 3 η p ⊆ {r1, r2} := by
        intro z hz; rw [mem_interiorOccupiedNeighbors] at hz
        have hz1 := (mem_interiorBox z).mp hz.1; have hd := hz.2.1
        simp only [manhattanDist_apply, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
          Fin.ext_iff, r1, r2] at hd ⊢; omega
      have hq_mem : q = r1 ∨ q = r2 := by
        simp only [manhattanDist_apply, Prod.ext_iff, Fin.ext_iff, r1, r2] at hdist ⊢; omega
      rcases hq_mem with hqr1 | hqr2
      · refine (Finset.card_le_card (t := {r2}) fun z hz ↦ ?_).trans_eq (Finset.card_singleton r2)
        rcases Finset.mem_insert.mp (hsub1 hz) with hz_eq | hm'
        · rw [hz_eq, ← hqr1] at hz
          have hz' := (mem_interiorOccupiedNeighbors.mp hz).2.2; rw [hq] at hz'; cases hz'
        · exact hm'
      · refine (Finset.card_le_card (t := {r1}) fun z hz ↦ ?_).trans_eq (Finset.card_singleton r1)
        rcases Finset.mem_insert.mp (hsub1 hz) with hz_eq | hm'
        · rw [hz_eq]; exact Finset.mem_singleton_self r1
        · rw [Finset.mem_singleton] at hm'; rw [hm', ← hqr2] at hz
          have hz' := (mem_interiorOccupiedNeighbors.mp hz).2.2; rw [hq] at hz'; cases hz'
    have h11 : η (⟨1, by decide⟩, ⟨1, by decide⟩) = true := by
      by_contra hf; rw [Bool.not_eq_true] at hf
      rcases hy1_ex with ⟨x, hx, hxv⟩
      have hx2 : x = ⟨2, by decide⟩ := by
        rcases hxv with h | h
        · exfalso; rw [show x = ⟨1, by decide⟩ from Fin.ext h, hf] at hx; cases hx
        · exact Fin.ext h
      subst hx2
      exact not_rob_y1 (Or.inr rfl) hx
        (hcard_nb_le hf (by simp) (by simp) (by simp [manhattanDist]))
    have h21 : η (⟨2, by decide⟩, ⟨1, by decide⟩) = true := by_contra fun hf ↦
      not_robust_peel_left_three hU hΔ_gt hrob hsub (Or.inl rfl) h11
        (hcard_nb_le (Bool.not_eq_true _ |>.mp hf) (by simp) (by simp) (by simp [manhattanDist]))
    have h12 : η (⟨1, by decide⟩, ⟨2, by decide⟩) = true := by_contra fun hf ↦
      not_robust_peel_left_three hU hΔ_gt hrob hsub (Or.inl rfl) h11
        (hcard_nb_le (Bool.not_eq_true _ |>.mp hf) (by simp) (by simp) (by simp [manhattanDist]))
    have h22 : η (⟨2, by decide⟩, ⟨2, by decide⟩) = true := by_contra fun hf ↦
      not_robust_peel_left_three hU hΔ_gt hrob hsub (Or.inr rfl) h12
        (hcard_nb_le (Bool.not_eq_true _ |>.mp hf) (by simp) (by simp) (by simp [manhattanDist]))
    have hrect : ∀ z : Box 3, η z = true ↔
        (1 ≤ z.1.val ∧ z.1.val ≤ 2 ∧ 1 ≤ z.2.val ∧ z.2.val ≤ 2) := by
      intro z; constructor
      · intro hz; have hzi := (mem_interiorBox z).mp (hsub (mem_occupiedSites.mpr hz)); omega
      · rintro ⟨h1, h2, h3, h4⟩
        rcases (by omega : z.1.val = 1 ∨ z.1.val = 2) with ha | ha <;>
          rcases (by omega : z.2.val = 1 ∨ z.2.val = 2) with hb | hb
        · rwa [show z = (⟨1, by decide⟩, ⟨1, by decide⟩) from Prod.ext (Fin.ext ha) (Fin.ext hb)]
        · rwa [show z = (⟨1, by decide⟩, ⟨2, by decide⟩) from Prod.ext (Fin.ext ha) (Fin.ext hb)]
        · rwa [show z = (⟨2, by decide⟩, ⟨1, by decide⟩) from Prod.ext (Fin.ext ha) (Fin.ext hb)]
        · rwa [show z = (⟨2, by decide⟩, ⟨2, by decide⟩) from Prod.ext (Fin.ext ha) (Fin.ext hb)]
    exact ⟨(isInteriorRectCluster_iff 3 η).mpr
      ⟨1, 2, 1, 2, le_rfl, by decide, by decide, le_rfl, by decide, by decide, hrect⟩, hside⟩
  · rintro ⟨hrect, hside⟩
    obtain ⟨x₀, x₁, y₀, y₁, hx0, hx01, hx1, hy0, hy01, hy1, hchar⟩ :=
      (isInteriorRectCluster_iff 3 η).mp hrect
    have hmin := circumscribingMinSide_of_rect hx01 (by omega) hy01 (by omega) hchar
    rw [hmin] at hside
    rcases (by omega : x₀ = 1 ∧ x₁ = 2) with ⟨rfl, rfl⟩
    rcases (by omega : y₀ = 1 ∧ y₁ = 2) with ⟨rfl, rfl⟩
    exact isRobust_of_interior_two_by_two hU hΔ_low hΔ_high le_rfl (by decide) le_rfl (by decide)
      hchar

private theorem hamiltonian_box_swap_interior {U Δ : ℝ} {L : ℕ} (ζ : Config L) {p q : Box L}
    (hp_int : p ∈ interiorBox L) (hq_int : q ∈ interiorBox L)
    (hpq : manhattanDist p q = 1) (hp : ζ p = true) (hq : ζ q = false) :
    hamiltonian U Δ (applyBond (.box p q hpq) ζ) =
      hamiltonian U Δ ζ + U * ((interiorOccupiedNeighbors L ζ p).card : ℝ) -
        U * (((interiorOccupiedNeighbors L ζ q).erase p).card : ℝ) := by
  have hne : q ≠ p := fun h ↦ by subst h; simp [manhattanDist_apply] at hpq
  let ζ₀ := Function.update ζ p false
  have hq0 : ζ₀ q = false := by simp only [ζ₀, Function.update_of_ne hne]; exact hq
  have hupd : applyBond (.box p q hpq) ζ = Function.update ζ₀ q true := by
    funext z; rw [applyBond_box_swap_apply ζ hpq hp hq]
    by_cases h1 : z = q
    · rw [h1]; simp [ζ₀]
    · by_cases h2 : z = p <;> simp [ζ₀, h1, h2, hne.symm]
  have hnb : interiorOccupiedNeighbors L ζ₀ q = (interiorOccupiedNeighbors L ζ q).erase p := by
    ext z; simp only [mem_interiorOccupiedNeighbors, Finset.mem_erase, ζ₀]
    by_cases hzp : z = p <;> simp_all
  rw [hupd, hamiltonian_update_interior_true U Δ ζ₀ hq_int hq0,
    hamiltonian_update_interior_false U Δ ζ hp_int hp, hnb]
  ring

private def mkCfg (L : ℕ) (S : Finset (ℕ × ℕ)) : Config L :=
  fun z ↦ decide ((z.1.val, z.2.val) ∈ S)

@[simp] private theorem mkCfg_apply (L : ℕ) (S : Finset (ℕ × ℕ)) (z : Box L) :
    mkCfg L S z = decide ((z.1.val, z.2.val) ∈ S) := rfl

private theorem interior_swap_mkCfg {U Δ : ℝ} {L : ℕ} (S : Finset (ℕ × ℕ))
    (p q : ℕ × ℕ) (hp_in : p ∈ S) (hq_not : q ∉ S)
    (hp_int : 1 ≤ p.1 ∧ p.1 < L ∧ 1 ≤ p.2 ∧ p.2 < L)
    (hq_int : 1 ≤ q.1 ∧ q.1 < L ∧ 1 ≤ q.2 ∧ q.2 < L)
    (hadj : Int.natAbs ((p.1 : ℤ) - q.1) + Int.natAbs ((p.2 : ℤ) - q.2) = 1)
    (hS_int : ∀ w ∈ S, 1 ≤ w.1 ∧ w.1 < L ∧ 1 ≤ w.2 ∧ w.2 < L) :
    KawasakiStep (mkCfg L S) (mkCfg L (insert q (S.erase p))) ∧
      hamiltonian U Δ (mkCfg L (insert q (S.erase p))) =
        hamiltonian U Δ (mkCfg L S) +
          U * ((S.filter fun w ↦ Int.natAbs ((p.1 : ℤ) - w.1) +
            Int.natAbs ((p.2 : ℤ) - w.2) = 1).card : ℝ) -
          U * (((S.erase p).filter fun w ↦ Int.natAbs ((q.1 : ℤ) - w.1) +
            Int.natAbs ((q.2 : ℤ) - w.2) = 1).card : ℝ) := by
  let pB : Box L := (⟨p.1, by omega⟩, ⟨p.2, by omega⟩)
  let qB : Box L := (⟨q.1, by omega⟩, ⟨q.2, by omega⟩)
  have hpq : manhattanDist pB qB = 1 := by simp only [manhattanDist_apply, pB, qB]; exact hadj
  have hp_occ : mkCfg L S pB = true := by simp [pB, hp_in]
  have hq_emp : mkCfg L S qB = false := by simp [qB, hq_not]
  have hstep_eq : applyBond (.box pB qB hpq) (mkCfg L S) = mkCfg L (insert q (S.erase p)) := by
    funext z; rw [applyBond_box_swap_apply (mkCfg L S) hpq hp_occ hq_emp]
    by_cases hzq : z = qB
    · subst hzq; simp [qB]
    · have hne_q : (z.1.val, z.2.val) ≠ q := fun h ↦ hzq (Prod.ext (Fin.ext (congrArg Prod.fst h))
        (Fin.ext (congrArg Prod.snd h)))
      by_cases hzp : z = pB
      · have hne_pq' : p ≠ q := fun h ↦ hq_not (h ▸ hp_in)
        have hne_pq : pB ≠ qB := fun h ↦ hne_pq' (by
          simp only [pB, qB, Prod.ext_iff, Fin.ext_iff] at h; exact Prod.ext h.1 h.2)
        subst hzp; simp [pB, hne_pq, hne_pq']
      · have hne_p : (z.1.val, z.2.val) ≠ p := fun h ↦ hzp (Prod.ext
          (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
        simp [hzq, hzp, hne_q, hne_p]
  have hpB_int : pB ∈ interiorBox L := (mem_interiorBox pB).mpr hp_int
  have hqB_int : qB ∈ interiorBox L := (mem_interiorBox qB).mpr hq_int
  have hH := hamiltonian_box_swap_interior (U := U) (Δ := Δ) (mkCfg L S) hpB_int hqB_int hpq
    hp_occ hq_emp
  rw [hstep_eq] at hH
  have hcard_p : (interiorOccupiedNeighbors L (mkCfg L S) pB).card =
      (S.filter fun w ↦ Int.natAbs ((p.1 : ℤ) - w.1) +
        Int.natAbs ((p.2 : ℤ) - w.2) = 1).card := by
    refine Finset.card_bij (fun z _ ↦ (z.1.val, z.2.val))
      (fun z hz ↦ by
        rw [mem_interiorOccupiedNeighbors] at hz
        simp only [Finset.mem_filter, mkCfg_apply, decide_eq_true_eq] at hz ⊢
        exact ⟨hz.2.2, by simpa [manhattanDist_apply, pB] using hz.2.1⟩)
      (fun a _ b _ h ↦ Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
      (fun w hw ↦ by
        simp only [Finset.mem_filter] at hw; have hw_int := hS_int w hw.1
        refine ⟨(⟨w.1, by omega⟩, ⟨w.2, by omega⟩), ?_, Prod.ext rfl rfl⟩
        rw [mem_interiorOccupiedNeighbors]
        exact ⟨(mem_interiorBox _).mpr hw_int, by simpa [manhattanDist_apply, pB] using hw.2,
          by simp [hw.1]⟩)
  have hcard_q : ((interiorOccupiedNeighbors L (mkCfg L S) qB).erase pB).card =
      ((S.erase p).filter fun w ↦ Int.natAbs ((q.1 : ℤ) - w.1) +
        Int.natAbs ((q.2 : ℤ) - w.2) = 1).card := by
    refine Finset.card_bij (fun z _ ↦ (z.1.val, z.2.val))
      (fun z hz ↦ by
        rw [Finset.mem_erase, mem_interiorOccupiedNeighbors] at hz
        simp only [Finset.mem_filter, Finset.mem_erase, mkCfg_apply, decide_eq_true_eq] at hz ⊢
        refine ⟨⟨fun h ↦ hz.1 (Prod.ext (Fin.ext (congrArg Prod.fst h))
          (Fin.ext (congrArg Prod.snd h))), hz.2.2.2⟩,
          by simpa [manhattanDist_apply, qB] using hz.2.2.1⟩)
      (fun a _ b _ h ↦ Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
      (fun w hw ↦ by
        simp only [Finset.mem_filter, Finset.mem_erase] at hw; have hw_int := hS_int w hw.1.2
        refine ⟨(⟨w.1, by omega⟩, ⟨w.2, by omega⟩), ?_, Prod.ext rfl rfl⟩
        rw [Finset.mem_erase, mem_interiorOccupiedNeighbors]
        refine ⟨fun h ↦ hw.1.1 (Prod.ext (Fin.mk.inj (congrArg Prod.fst h))
          (Fin.mk.inj (congrArg Prod.snd h))),
          (mem_interiorBox _).mpr hw_int, by simpa [manhattanDist_apply, qB] using hw.2,
          by simp [hw.1.2]⟩)
  rw [hcard_p, hcard_q] at hH; exact ⟨⟨.box pB qB hpq, hstep_eq.symm⟩, hH⟩

private theorem entry_walk_to_four_two {U Δ : ℝ} {L : ℕ} (hL : 5 ≤ L)
    (S₀ : Finset (ℕ × ℕ)) (hS₀ : ∀ w ∈ S₀, 1 ≤ w.1 ∧ w.1 ≤ 2 ∧ 1 ≤ w.2 ∧ w.2 ≤ 4) :
    let cfgAt : ℕ → Config L := fun k ↦
      fun z ↦ decide ((z.1.val, z.2.val) ∈ S₀ ∨ (z.1.val = k ∧ z.2.val = 2))
    ∃ ω : KawasakiPath (mkCfg L S₀) (cfgAt 4),
      pathMaxEnergy U Δ ω ≤ max (hamiltonian U Δ (mkCfg L S₀))
        (hamiltonian U Δ (mkCfg L S₀) + Δ) ∧
      hamiltonian U Δ (cfgAt 4) = hamiltonian U Δ (mkCfg L S₀) + Δ := by
  intro cfgAt
  let y2 : Fin (L + 1) := ⟨2, by omega⟩
  have hupd_cfg : ∀ (k : ℕ) (hk : k ≤ L),
      cfgAt k = Function.update (mkCfg L S₀) (⟨k, by omega⟩, y2) true := by
    intro k hk; funext z
    by_cases hzk : z = (⟨k, by omega⟩, y2)
    · subst hzk; simp [cfgAt, y2]
    · have : ¬ (z.1.val = k ∧ z.2.val = 2) := fun ⟨h1, h2⟩ ↦
        hzk (Prod.ext (Fin.ext h1) (Fin.ext h2))
      simp [hzk, cfgAt, this]
  have hH_cfg : ∀ (k : ℕ) (hk4 : 4 ≤ k) (hkL : k ≤ L),
      hamiltonian U Δ (cfgAt k) = hamiltonian U Δ (mkCfg L S₀) + Δ := by
    intro k hk4 hkL
    let pk : Box L := (⟨k, by omega⟩, y2)
    have hpk_emp : mkCfg L S₀ pk = false := by
      rw [Bool.eq_false_iff]; intro h; have := (hS₀ _ (by simpa [pk] using h)).2.1; omega
    rw [hupd_cfg k hkL]
    by_cases hbd : pk ∈ interiorBoundary L
    · exact hamiltonian_update_boundary_true U Δ (mkCfg L S₀) hbd hpk_emp
    · have hpk_int : pk ∈ interiorBox L := by
        rw [interiorBox_eq_sdiff]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbd⟩
      have hnb : (interiorOccupiedNeighbors L (mkCfg L S₀) pk).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro z hz; rw [mem_interiorOccupiedNeighbors] at hz
        have hzx := (hS₀ _ (by simpa using hz.2.2)).2.1
        have hd := hz.2.1; simp only [manhattanDist_apply, pk] at hd; omega
      rw [hamiltonian_update_interior_true U Δ (mkCfg L S₀) hpk_int hpk_emp, hnb]; simp
  let bdy : Box L := (⟨L, by omega⟩, y2)
  have hbdy_out : outsideBox L (stepZ2 bdy ⟨0, by decide⟩) :=
    Or.inr (Or.inl (by simp [stepZ2, bdy]))
  have hstep0 : KawasakiStep (mkCfg L S₀) (cfgAt L) := by
    refine ⟨.entry bdy ⟨0, by decide⟩ hbdy_out, ?_⟩
    rw [hupd_cfg L le_rfl]; funext z; rw [applyBond_entry_apply]
    split_ifs with h <;> simp [h, bdy]
  have hH_L : hamiltonian U Δ (cfgAt L) = hamiltonian U Δ (mkCfg L S₀) + Δ :=
    hH_cfg L (by omega) le_rfl
  have hwalk : ∀ r k : ℕ, k = 4 + r → k ≤ L →
      ∃ ω : KawasakiPath (cfgAt k) (cfgAt 4),
        pathMaxEnergy U Δ ω ≤ hamiltonian U Δ (cfgAt k) := by
    intro r; induction r with
    | zero => intro k hk _; subst hk; exact ⟨.nil _, by simp⟩
    | succ r ih =>
        intro k hk hr
        have hk' : k = 4 + r + 1 := by omega
        subst hk'
        let p : Box L := (⟨4 + r + 1, by omega⟩, y2); let q : Box L := (⟨4 + r, by omega⟩, y2)
        have hpq : manhattanDist p q = 1 := by simp [manhattanDist_apply, p, q]
        have hp_occ : cfgAt (4 + r + 1) p = true := by simp [cfgAt, p, y2]
        have hq_emp : cfgAt (4 + r + 1) q = false := by
          rw [Bool.eq_false_iff]; intro h; simp only [cfgAt, decide_eq_true_eq, q, y2] at h
          rcases h with h | ⟨h1, _⟩
          · exact absurd (hS₀ _ h).2.1 (by omega)
          · omega
        have hp_nmem : (4 + r + 1, y2.val) ∉ S₀ := fun h ↦ absurd (hS₀ _ h).2.1 (by omega)
        have hstep_r : KawasakiStep (cfgAt (4 + r + 1)) (cfgAt (4 + r)) := by
          refine ⟨.box p q hpq, funext fun z ↦ ?_⟩
          rw [applyBond_box_swap_apply (cfgAt (4 + r + 1)) hpq hp_occ hq_emp,
            hupd_cfg (4 + r) (by omega), hupd_cfg (4 + r + 1) (by omega)]
          have hne : q ≠ p := by simp [Prod.ext_iff, Fin.ext_iff, p, q]
          by_cases h1 : z = q
          · subst h1; simp [q]
          · by_cases h2 : z = p
            · subst h2; simp [p, q, y2, hne.symm, hp_nmem]
            · simp [h1, h2, p, q]
        obtain ⟨ω_tail, hmax_tail⟩ := ih (4 + r) rfl (by omega)
        have hH_eq : hamiltonian U Δ (cfgAt (4 + r)) = hamiltonian U Δ (cfgAt (4 + r + 1)) := by
          rw [hH_cfg (4 + r) (by omega) (by omega), hH_cfg (4 + r + 1) (by omega) hr]
        exact ⟨.cons hstep_r ω_tail, by rw [pathMaxEnergy_cons]; exact max_le le_rfl (by linarith)⟩
  obtain ⟨ω_w, hmax_w⟩ := hwalk (L - 4) L (by omega) le_rfl
  refine ⟨.cons hstep0 ω_w, ?_, hH_cfg 4 le_rfl (by omega)⟩
  rw [pathMaxEnergy_cons]
  exact max_le (le_max_left _ _) (le_trans hmax_w (by rw [hH_L]; exact le_max_right _ _))

/-- Counterexample showing that even restricting Lemma 2.1 to interior rectangular clusters fails
for all `L ≥ 5`, `U > 0`, and `(3 / 2) * U < Δ < 2 * U`: the interior `2 × 4` rectangle
`{1, 2} × {1, 2, 3, 4} ⊆ Λ₀` has `circumscribingMinSide = 2 > 1`, yet a single entering particle
(`+Δ`) can roll the bottom `2 × 1` row around the corner and up the side to reach the `3 × 3`
interior square `{1, 2, 3} × {2, 3, 4}` at energy `H(η) + Δ - 2U < H(η)` with peak energy
`H(η) + Δ < H(η) + 2U`, so `V_η ≤ Δ < 2U` and `η` is not robust. -/
theorem not_interior_two_by_four_robust
    {L : ℕ} (hL : 5 ≤ L) {U Δ : ℝ} (hU : 0 < U)
    (hΔ_low : (3 / 2) * U < Δ) (hΔ_high : Δ < 2 * U) :
    ∃ η : Config L,
      IsInteriorRectCluster L η ∧ 1 < circumscribingMinSide L η ∧ ¬ IsRobust U Δ η := by
  let S₀ : Finset (ℕ × ℕ) := {(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(2,3),(2,4)}; let η := mkCfg L S₀
  have hS₀_rect : ∀ z : Box L, η z = true ↔
      (1 ≤ z.1.val ∧ z.1.val ≤ 2 ∧ 1 ≤ z.2.val ∧ z.2.val ≤ 4) := by
    intro z; simp only [η, mkCfg_apply, decide_eq_true_eq, S₀, Finset.mem_insert,
      Finset.mem_singleton, Prod.ext_iff]; omega
  have hintRect : IsInteriorRectCluster L η :=
    (isInteriorRectCluster_iff L η).mpr
      ⟨1, 2, 1, 4, le_rfl, by decide, by omega, le_rfl, by decide, by omega, hS₀_rect⟩
  have hside : 1 < circumscribingMinSide L η := by
    rw [circumscribingMinSide_of_rect (by decide) (by omega) (by decide) (by omega) hS₀_rect]
    decide
  have hS₀_bounds : ∀ w ∈ S₀, 1 ≤ w.1 ∧ w.1 ≤ 2 ∧ 1 ≤ w.2 ∧ w.2 ≤ 4 := by decide
  obtain ⟨ω₀, hmax₀, hH₀⟩ := entry_walk_to_four_two (U := U) (Δ := Δ) hL S₀ hS₀_bounds
  let S₁ : Finset (ℕ × ℕ) := insert (4, 2) S₀
  have hcfg4_eq : (fun z : Box L ↦
      decide ((z.1.val, z.2.val) ∈ S₀ ∨ (z.1.val = 4 ∧ z.2.val = 2))) = mkCfg L S₁ := by
    funext z; simp only [mkCfg_apply, S₁, Finset.mem_insert, Prod.ext_iff]; simp [or_comm]
  have hwalk1 : ∃ ω₁ : KawasakiPath (mkCfg L S₀) (mkCfg L S₁),
      pathMaxEnergy U Δ ω₁ ≤ max (hamiltonian U Δ η) (hamiltonian U Δ η + Δ) := by
    rw [← hcfg4_eq]; exact ⟨ω₀, hmax₀⟩
  obtain ⟨ω₁, hmax₁⟩ := hwalk1
  have hH₁ : hamiltonian U Δ (mkCfg L S₁) = hamiltonian U Δ η + Δ := by rw [← hcfg4_eq]; exact hH₀
  let S₂ := insert (3, 2) (S₁.erase (4, 2)); let S₃ := insert (3, 1) (S₂.erase (2, 1))
  let S₄ := insert (2, 1) (S₃.erase (1, 1)); let S₅ := insert (3, 3) (S₄.erase (3, 2))
  let S₆ := insert (3, 2) (S₅.erase (3, 1)); let S₇ := insert (3, 1) (S₆.erase (2, 1))
  let S₈ := insert (3, 4) (S₇.erase (3, 3)); let S₉ := insert (3, 3) (S₈.erase (3, 2))
  let S₁₀ := insert (3, 2) (S₉.erase (3, 1))
  let go (S S' : Finset (ℕ × ℕ)) (p q : ℕ × ℕ) (cp cq : ℕ)
      (hS' : S' = insert q (S.erase p) := by rfl)
      (hp : p ∈ S := by decide) (hq : q ∉ S := by decide)
      (hp4 : 1 ≤ p.1 ∧ p.1 ≤ 4 ∧ 1 ≤ p.2 ∧ p.2 ≤ 4 := by decide)
      (hq4 : 1 ≤ q.1 ∧ q.1 ≤ 4 ∧ 1 ≤ q.2 ∧ q.2 ≤ 4 := by decide)
      (hadj : Int.natAbs ((p.1 : ℤ) - q.1) + Int.natAbs ((p.2 : ℤ) - q.2) = 1 := by decide)
      (hS : ∀ w ∈ S, 1 ≤ w.1 ∧ w.1 ≤ 4 ∧ 1 ≤ w.2 ∧ w.2 ≤ 4 := by decide)
      (hcp : (S.filter fun w ↦ Int.natAbs ((p.1 : ℤ) - w.1) +
        Int.natAbs ((p.2 : ℤ) - w.2) = 1).card = cp := by decide)
      (hcq : ((S.erase p).filter fun w ↦ Int.natAbs ((q.1 : ℤ) - w.1) +
        Int.natAbs ((q.2 : ℤ) - w.2) = 1).card = cq := by decide) := by
    have st := interior_swap_mkCfg (U := U) (Δ := Δ) (L := L) S p q hp hq
      ⟨hp4.1, by omega, hp4.2.2.1, by omega⟩ ⟨hq4.1, by omega, hq4.2.2.1, by omega⟩ hadj
      (fun w hw ↦ by have := hS w hw; exact ⟨this.1, by omega, this.2.2.1, by omega⟩)
    rw [← hS'] at st
    exact And.intro st.1 (by have h := st.2; rw [hcp, hcq] at h; exact h)
  have s1 := go S₁ S₂ (4,2) (3,2) 0 1; have s2 := go S₂ S₃ (2,1) (3,1) 2 1
  have s3 := go S₃ S₄ (1,1) (2,1) 1 2; have s4 := go S₄ S₅ (3,2) (3,3) 2 1
  have s5 := go S₅ S₆ (3,1) (3,2) 1 2; have s6 := go S₆ S₇ (2,1) (3,1) 1 1
  have s7 := go S₇ S₈ (3,3) (3,4) 2 1; have s8 := go S₈ S₉ (3,2) (3,3) 2 2
  have s9 := go S₉ S₁₀ (3,1) (3,2) 0 2
  have h1 := s1.2; have h2 := s2.2; have h3 := s3.2; have h4 := s4.2; have h5 := s5.2
  have h6 := s6.2; have h7 := s7.2; have h8 := s8.2; have h9 := s9.2
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8 h9
  let ω_tail : KawasakiPath (mkCfg L S₁) (mkCfg L S₁₀) :=
    .cons s1.1 (.cons s2.1 (.cons s3.1 (.cons s4.1 (.cons s5.1
      (.cons s6.1 (.cons s7.1 (.cons s8.1 (.cons s9.1 (.nil _)))))))))
  have hmax_tail : pathMaxEnergy U Δ ω_tail ≤ hamiltonian U Δ η + Δ := by
    simp only [ω_tail, pathMaxEnergy_cons, pathMaxEnergy_nil]
    repeat (first | apply max_le | linarith)
  have hlow : mkCfg L S₁₀ ∈ lowerEnergySet U Δ η := mem_lowerEnergySet.mpr (by linarith)
  have hmax_full : pathMaxEnergy U Δ (ω₁.append ω_tail) ≤ hamiltonian U Δ η + Δ := by
    rw [pathMaxEnergy_append]; exact max_le (le_trans hmax₁ (max_le (by linarith) le_rfl)) hmax_tail
  have hstab := stabilityLevel_le_of_path hlow (ω₁.append ω_tail)
  refine ⟨η, hintRect, hside, fun hrob ↦ ?_⟩
  have h2U : ((2 * U : ℝ) : WithTop ℝ) ≤ stabilityLevel U Δ η :=
    hrob.2.elim le_of_lt fun h ↦ h.1.ge
  have hcmp := WithTop.coe_le_coe.mp (le_trans h2U hstab); exact (fun _ ↦ by linarith) hU

/-! ## 8. Microscopic MDP Action Space and Reward Functions -/

/-- Microscopic control actions $a \in A(\eta)$: either do nothing ($a = 0$) or interchange
particles along an oriented nearest-neighbor bond $b = (x \to y) \in \Lambda^{*, \mathrm{orie}}$. -/
inductive MicroAction (L : ℕ) : Type
  | stay : MicroAction L
  | swap (x y : Box L) (h : manhattanDist x y = 1) : MicroAction L
  deriving DecidableEq
/-- The post-decision configuration $\eta^a$ obtained immediately after applying $a$ to $\eta$. -/
def postDecisionConfig {L : ℕ} (a : MicroAction L) (η : Config L) : Config L :=
  match a with | .stay => η | .swap x y h => applyBond (.box x y h) η
@[simp] theorem postDecisionConfig_stay {L : ℕ} (η : Config L) :
    postDecisionConfig (.stay : MicroAction L) η = η := by rfl
@[simp] theorem postDecisionConfig_swap {L : ℕ} (x y : Box L) (h : manhattanDist x y = 1)
    (η : Config L) : postDecisionConfig (.swap x y h) η = applyBond (.box x y h) η := by rfl
/-- Predicate asserting that $\eta$ is constant across all sites in $\Lambda$. -/
@[expose] def isUniformConfig {L : ℕ} (η : Config L) : Prop := ∀ x y : Box L, η x = η y
/-- Finite type instance for `MicroAction L`. -/
noncomputable scoped instance instFintypeMicroAction (L : ℕ) : Fintype (MicroAction L) :=
  Fintype.ofEquiv (Unit ⊕ {p : Box L × Box L // manhattanDist p.1 p.2 = 1})
    { toFun := fun | Sum.inl () => .stay | Sum.inr ⟨(x, y), h⟩ => .swap x y h
      invFun := fun | .stay => Sum.inl () | .swap x y h => Sum.inr ⟨(x, y), h⟩
      left_inv := fun s ↦ by rcases s with ⟨⟩ | ⟨⟨x, y⟩, h⟩ <;> rfl
      right_inv := fun a ↦ by cases a <;> rfl }
/-- The microscopic action space $A(\eta)$ of admissible actions at configuration $\eta$. -/
noncomputable def microActionSpace (L : ℕ) (η : Config L) : Finset (MicroAction L) := by
  classical
  exact if isUniformConfig η then {.stay}
  else Finset.univ.filter fun a ↦ match a with | .stay => False | .swap x y _ => η x ≠ η y
theorem microActionSpace_def (L : ℕ) (η : Config L) [Decidable (isUniformConfig η)]
    [DecidablePred fun a : MicroAction L ↦
      match a with | .stay => False | .swap x y _ => η x ≠ η y] :
    microActionSpace L η = if isUniformConfig η then {.stay} else Finset.univ.filter fun a ↦
      match a with | .stay => False | .swap x y _ => η x ≠ η y := by
  classical
  unfold microActionSpace; split_ifs <;> first | rfl | (ext a; simp; rfl)
theorem mem_microActionSpace_iff {L : ℕ} (η : Config L) (a : MicroAction L) :
    a ∈ microActionSpace L η ↔ (isUniformConfig η ∧ a = .stay) ∨
      (¬ isUniformConfig η ∧ match a with | .stay => False | .swap x y _ => η x ≠ η y) := by
  classical
  unfold microActionSpace; split_ifs with hunif <;> [simp [hunif]; (cases a <;> simp [hunif])]
theorem microActionSpace_nonempty {L : ℕ} (η : Config L) : (microActionSpace L η).Nonempty := by
  classical
  unfold microActionSpace; split_ifs with hunif
  · exact ⟨.stay, Finset.mem_singleton_self _⟩
  · unfold isUniformConfig at hunif; push Not at hunif; obtain ⟨x, y, hne⟩ := hunif
    have hstep : ∀ d : ℕ, ∀ u v : Box L, manhattanDist u v = d → η u ≠ η v →
        ∃ a b : Box L, manhattanDist a b = 1 ∧ η a ≠ η b := by
      intro d; induction d with
      | zero => intro u v h0 huv; rw [manhattanDist_eq_zero_iff] at h0; exact absurd (h0 ▸ rfl) huv
      | succ d ihd =>
          intro u v hd huv
          have go (u' : Box L) (h1 : manhattanDist u u' = 1) (hd' : manhattanDist u' v = d) :
              ∃ a b : Box L, manhattanDist a b = 1 ∧ η a ≠ η b :=
            if heq : η u = η u' then ihd u' v hd' (heq ▸ huv) else ⟨u, u', h1, heq⟩
          by_cases h1 : u.1.val = v.1.val
          · by_cases hlt : u.2.val < v.2.val <;>
              [refine go (u.1, ⟨u.2.val + 1, by omega⟩) ?_ ?_;
               refine go (u.1, ⟨u.2.val - 1, by omega⟩) ?_ ?_] <;>
              (simp only [manhattanDist_apply, h1] at hd ⊢; omega)
          · by_cases hlt : u.1.val < v.1.val <;>
              [refine go (⟨u.1.val + 1, by omega⟩, u.2) ?_ ?_;
               refine go (⟨u.1.val - 1, by omega⟩, u.2) ?_ ?_] <;>
              (simp only [manhattanDist_apply] at hd ⊢; omega)
    obtain ⟨a, b, hab, hne_ab⟩ := hstep (manhattanDist x y) x y rfl hne
    exact ⟨.swap a b hab, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_ab⟩⟩
/-- First microscopic reward function $r_1(\eta, a) = \mathbf{1}_{\{\eta = \eta^*\}}$. -/
def microReward1 {L : ℕ} (η : Config L) (_a : MicroAction L) : ℝ :=
  if η = fullConfig L then 1 else 0
theorem microReward1_def {L : ℕ} :
    @microReward1 L = fun η _a ↦ if η = fullConfig L then 1 else 0 := by rfl
@[simp] theorem microReward1_apply {L : ℕ} (η : Config L) (a : MicroAction L) :
    microReward1 η a = if η = fullConfig L then 1 else 0 := by rfl
/-- Second microscopic reward function $r_2(\eta, a) = -[H(\eta^a) - H(\eta)]$. -/
def microReward2 (U Δ : ℝ) {L : ℕ} (η : Config L) (a : MicroAction L) : ℝ :=
  -(hamiltonian U Δ (postDecisionConfig a η) - hamiltonian U Δ η)
theorem microReward2_def (U Δ : ℝ) {L : ℕ} :
    @microReward2 U Δ L = fun η a ↦
      -(hamiltonian U Δ (postDecisionConfig a η) - hamiltonian U Δ η) := by rfl
@[simp] theorem microReward2_apply (U Δ : ℝ) {L : ℕ} (η : Config L) (a : MicroAction L) :
    microReward2 U Δ η a = -(hamiltonian U Δ (postDecisionConfig a η) - hamiltonian U Δ η) := by rfl
theorem microReward2_stay (U Δ : ℝ) {L : ℕ} (η : Config L) :
    microReward2 U Δ η (.stay : MicroAction L) = 0 := by simp
end
end Papers.arxiv_2603_18903
