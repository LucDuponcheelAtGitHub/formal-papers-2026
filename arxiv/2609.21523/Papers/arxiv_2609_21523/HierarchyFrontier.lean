module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "What Must Survive? Exact
   Task-Information--State Frontiers Under Partial Task Revelation", arXiv:2609.21523 (v2),
   https://arxiv.org/abs/2609.21523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21523.Defs
public import Mathlib.Order.SupIndep

import Papers.arxiv_2609_21523.ExactFrontier
import Papers.arxiv_2609_21523.SchedulingLPT
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Hierarchical Multi-Task Frontier Theorem (Section 3.3, Proposition 3.1)

Formalizes Proposition 3.1 (`prop:hierarchy`, eq. `eq:hierarchyfrontier`) and the joint
no-advice rank formula for general two-level task families
$W_{j,\ell} = W_0 \oplus G_j \oplus V_{j,\ell}$ of Katende (arXiv:2609.21523v2, Section 3.3):

- `exactFrontier_hierarchy`: When $h \ge g L$ and $q \le K \le q L$, setting
  $k_K = \min\{L, \lfloor K / q \rfloor\}$, $p^*(K) = c + h + g \lceil L / k_K \rceil$.
- `exactFrontier_hierarchy_total`: $p^*(1) = c + q h + q L g$.

## Source correspondence

- `main.tex` (arXiv:2609.21523v2): Section 3.3 (`prop:hierarchy`,
  L415–448), eq. `eq:hierarchyfrontier` (L432–436).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21523

open Module

section HierarchyFrontier

private lemma rowSpace_stackedOp_loc {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (C : Finset ι) :
    rowSpace (stackedOp T C) = ⨆ u ∈ C, rowSpace (T u) := by
  have hker : LinearMap.ker (stackedOp T C) = ⨅ u ∈ C, LinearMap.ker (T u) := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_iInf]
    constructor
    · intro hx u hu
      have h0 := congrArg (fun y : StackedCodomain r C ↦ y ⟨u, hu⟩) hx
      simpa only [stackedOp_apply, PiLp.zero_apply] using h0
    · intro hx
      ext u i
      change (stackedOp T C x u) i = 0
      rw [stackedOp_apply, hx u.1 u.2, PiLp.zero_apply]
  have horth : (⨆ u ∈ C, rowSpace (T u))ᗮ = LinearMap.ker (stackedOp T C) := by
    ext x
    let fx : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := innerₛₗ ℝ x
    have hfx_ker : ∀ (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
        x ∈ Sᗮ ↔ S ≤ LinearMap.ker fx := fun S ↦ by
      rw [Submodule.mem_orthogonal]
      exact ⟨fun h y hy ↦ LinearMap.mem_ker.mpr (by simpa [fx, real_inner_comm] using h y hy),
        fun h y hy ↦ by simpa [fx, real_inner_comm] using LinearMap.mem_ker.mp (h hy)⟩
    rw [hfx_ker, iSup₂_le_iff]
    simp_rw [← hfx_ker, rowSpace_def, Submodule.orthogonal_orthogonal]
    rw [hker]
    simp only [Submodule.mem_iInf]
  rw [rowSpace_def, ← horth, Submodule.orthogonal_orthogonal]

private lemma finrank_rowSpace_loc {n : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] F) :
    Module.finrank ℝ (rowSpace L) = taskRank L := by
  rw [rowSpace_def, taskRank_def]
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  have h2 := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker L)
  omega

private lemma finrank_biSup_eq_sum_loc {ι : Type*} {E : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {S : ι → Submodule ℝ E} (hind : iSupIndep S) (C : Finset ι) :
    Module.finrank ℝ (↥(⨆ u ∈ C, S u : Submodule ℝ E)) =
      ∑ u ∈ C, Module.finrank ℝ (S u) := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsup_eq : (⨆ u ∈ insert a s, S u) = S a ⊔ ⨆ u ∈ s, S u := by
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun u hu ↦ ?_
        rcases Finset.mem_insert.mp hu with rfl | hus
        · exact le_sup_left
        · exact (le_biSup S hus).trans le_sup_right
      · exact sup_le (le_biSup S (Finset.mem_insert_self a s))
          (iSup₂_le fun u hus ↦ le_biSup S (Finset.mem_insert_of_mem hus))
    rw [hsup_eq, Finset.sum_insert ha]
    have hdisj : Disjoint (S a) (⨆ u ∈ s, S u) := by
      have h1 : (⨆ u ∈ s, S u) ≤ ⨆ u ∈ ({a}ᶜ : Set ι), S u := by
        refine iSup₂_le fun u hu ↦ ?_
        have hne : u ≠ a := fun heq ↦ ha (heq ▸ hu)
        exact le_iSup₂ (f := fun v _ ↦ S v) u hne
      exact (hind.disjoint_biSup (x := a) (y := ({a}ᶜ : Set ι)) (by simp)).mono_right h1
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (S a) (⨆ u ∈ s, S u)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
    rw [hadd, ih]

private lemma stackedRank_hierarchy_cell {n q L c h g : ℕ}
    {r : Fin q × Fin L → ℕ}
    (T : ∀ u : Fin q × Fin L, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (W0 : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (G : Fin q → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (V : Fin q × Fin L → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hdecomp : ∀ j ℓ, rowSpace (T (j, ℓ)) = W0 ⊔ G j ⊔ V (j, ℓ))
    (hind : iSupIndep (fun s : Option (Fin q ⊕ (Fin q × Fin L)) ↦
      match s with
      | none => W0
      | some (.inl j) => G j
      | some (.inr u) => V u))
    (hc : Module.finrank ℝ W0 = c)
    (hh : ∀ j : Fin q, Module.finrank ℝ (G j) = h)
    (hg : ∀ u : Fin q × Fin L, Module.finrank ℝ (V u) = g)
    {C : Finset (Fin q × Fin L)} (hC : C.Nonempty) :
    stackedRank T C = c + h * (C.image Prod.fst).card + g * C.card := by
  classical
  let block : Option (Fin q ⊕ (Fin q × Fin L)) → Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    fun s ↦ match s with
      | none => W0
      | some (.inl j) => G j
      | some (.inr u) => V u
  let S_G : Finset (Option (Fin q ⊕ (Fin q × Fin L))) :=
    (C.image Prod.fst).image (fun j ↦ some (.inl j))
  let S_V : Finset (Option (Fin q ⊕ (Fin q × Fin L))) :=
    C.image (fun u ↦ some (.inr u))
  let S_C : Finset (Option (Fin q ⊕ (Fin q × Fin L))) := insert none (S_G ∪ S_V)
  have hrow_eq : rowSpace (stackedOp T C) = ⨆ s ∈ S_C, block s := by
    rw [rowSpace_stackedOp_loc]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun u hu ↦ ?_
      rw [hdecomp u.1 u.2]
      refine sup_le (sup_le ?_ ?_) ?_
      · exact le_biSup block (Finset.mem_insert_self none _)
      · have hmemG : (some (.inl u.1) : Option (Fin q ⊕ (Fin q × Fin L))) ∈ S_C :=
          Finset.mem_insert_of_mem (Finset.mem_union_left S_V
            (Finset.mem_image.mpr ⟨u.1, Finset.mem_image.mpr ⟨u, hu, rfl⟩, rfl⟩))
        exact le_biSup block hmemG
      · have hmemV : (some (.inr u) : Option (Fin q ⊕ (Fin q × Fin L))) ∈ S_C :=
          Finset.mem_insert_of_mem (Finset.mem_union_right S_G
            (Finset.mem_image.mpr ⟨u, hu, rfl⟩))
        exact le_biSup block hmemV
    · refine iSup₂_le fun s hs ↦ ?_
      rcases Finset.mem_insert.mp hs with rfl | hsu
      · obtain ⟨u₀, hu₀⟩ := hC
        have h1 : block none ≤ W0 ⊔ G u₀.1 ⊔ V (u₀.1, u₀.2) := le_sup_left.trans' le_sup_left
        rw [← hdecomp u₀.1 u₀.2] at h1
        exact h1.trans (le_biSup (fun u ↦ rowSpace (T u)) hu₀)
      · rcases Finset.mem_union.mp hsu with hsG | hsV
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hsG
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
          have h1 : G u.1 ≤ W0 ⊔ G u.1 ⊔ V (u.1, u.2) := le_sup_right.trans le_sup_left
          rw [← hdecomp u.1 u.2] at h1
          exact h1.trans (le_biSup (fun v ↦ rowSpace (T v)) hu)
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hsV
          have h1 : V u ≤ W0 ⊔ G u.1 ⊔ V (u.1, u.2) := le_sup_right
          rw [← hdecomp u.1 u.2] at h1
          exact h1.trans (le_biSup (fun v ↦ rowSpace (T v)) hu)
  rw [stackedRank_def, ← finrank_rowSpace_loc (stackedOp T C), hrow_eq,
    finrank_biSup_eq_sum_loc hind S_C]
  have hnone : none ∉ S_G ∪ S_V := by simp [S_G, S_V]
  have hdisj : Disjoint S_G S_V := by
    rw [Finset.disjoint_left]
    intro s hsG hsV
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hsG
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp hsV
    cases heq
  rw [Finset.sum_insert hnone, Finset.sum_union hdisj]
  have hsumG : ∑ s ∈ S_G, finrank ℝ (block s) = h * (C.image Prod.fst).card := by
    dsimp only [S_G]
    rw [Finset.sum_image (f := fun s ↦ finrank ℝ (block s))
      (fun j₁ _ j₂ _ h12 ↦ by cases h12; rfl)]
    simp [block, hh, mul_comm]
  have hsumV : ∑ s ∈ S_V, finrank ℝ (block s) = g * C.card := by
    dsimp only [S_V]
    rw [Finset.sum_image (f := fun s ↦ finrank ℝ (block s))
      (fun u₁ _ u₂ _ h12 ↦ by cases h12; rfl)]
    simp [block, hg, mul_comm]
  rw [hsumG, hsumV]
  dsimp only [block]
  rw [hc]
  ring

private lemma le_mul_ceil_div_loc (a b : ℕ) (hb : 1 ≤ b) :
    a ≤ b * ((a + b - 1) / b) := by
  have hlt := Nat.lt_mul_div_succ (a + b - 1) hb
  rw [mul_add, mul_one] at hlt
  omega

private lemma ceil_div_le_of_le_mul_loc {a b k : ℕ} (hb : 1 ≤ b) (h : a ≤ k * b) :
    (a + b - 1) / b ≤ k := by
  rw [mul_comm] at h
  have hlt : a + b - 1 < b * (k + 1) := by rw [mul_add, mul_one]; omega
  exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt)

private lemma ceil_div_nat_eq_loc (a b : ℕ) (hb : 1 ≤ b) :
    Nat.ceil ((a : ℝ) / (b : ℝ)) = (a + b - 1) / b := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  refine le_antisymm ?_ ?_
  · rw [Nat.ceil_le, div_le_iff₀ hb_pos, mul_comm]
    exact_mod_cast le_mul_ceil_div_loc a b hb
  · have hle : ((Nat.ceil ((a : ℝ) / b) : ℕ) : ℝ) ≥ (a : ℝ) / b := Nat.le_ceil _
    rw [ge_iff_le, div_le_iff₀ hb_pos] at hle
    have hnat : a ≤ Nat.ceil ((a : ℝ) / b) * b := by exact_mod_cast hle
    exact ceil_div_le_of_le_mul_loc hb hnat

/-- **Proposition 3.1 (`prop:hierarchy`, exact two-level frontier eq. `eq:hierarchyfrontier`).**
For a two-level task family $W_{j,\ell} = W_0 \oplus G_j \oplus V_{j,\ell}$ with
$h \ge g L$ and $q \le K \le q L$, setting $k_K = \min\{L, \lfloor K/q \rfloor\}$,
$p^*(K) = c + h + g \lceil L / k_K \rceil$. -/
theorem exactFrontier_hierarchy {n q L c h g K : ℕ} (hq : 1 ≤ q) (hL : 1 ≤ L)
    {r : Fin q × Fin L → ℕ}
    (T : ∀ u : Fin q × Fin L, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (W0 : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (G : Fin q → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (V : Fin q × Fin L → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hdecomp : ∀ j ℓ, rowSpace (T (j, ℓ)) = W0 ⊔ G j ⊔ V (j, ℓ))
    (hind : iSupIndep (fun s : Option (Fin q ⊕ (Fin q × Fin L)) ↦
      match s with
      | none => W0
      | some (.inl j) => G j
      | some (.inr u) => V u))
    (hc : Module.finrank ℝ W0 = c)
    (hh : ∀ j : Fin q, Module.finrank ℝ (G j) = h)
    (hg : ∀ u : Fin q × Fin L, Module.finrank ℝ (V u) = g)
    (hge : g * L ≤ h) (hKq : q ≤ K) (hKqL : K ≤ q * L) :
    let k_K := min L (K / q)
    exactFrontier T K = c + h + g * Nat.ceil ((L : ℝ) / k_K) := by
  classical
  intro k_K
  have hk_div_pos : 1 ≤ K / q := Nat.div_pos hKq hq
  have hk_div_le : K / q ≤ L := Nat.div_le_of_le_mul (by linarith)
  have hk_eq : k_K = K / q := min_eq_right hk_div_le
  have hk_pos : 1 ≤ k_K := hk_eq ▸ hk_div_pos
  have hK1 : 1 ≤ K := hq.trans hKq
  have hceil_eq : Nat.ceil ((L : ℝ) / k_K) = (L + k_K - 1) / k_K :=
    ceil_div_nat_eq_loc L k_K hk_pos
  let step := (L + k_K - 1) / k_K
  have hstep_pos : 1 ≤ step := by
    have : k_K ≤ L + k_K - 1 := by omega
    exact Nat.div_pos this hk_pos
  have hL_le : L ≤ k_K * step := le_mul_ceil_div_loc L k_K hk_pos
  have hqk_le : q * k_K ≤ K := by
    rw [hk_eq]
    exact Nat.mul_div_le K q
  let a : Fin q × Fin L → Fin K := fun u ↦ ⟨u.1.1 * k_K + u.2.1 / step, by
    have hq_lt : u.1.1 + 1 ≤ q := u.1.2
    have hl_lt : u.2.1 / step < k_K :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_le u.2.2 (by rw [mul_comm]; exact hL_le))
    have h1 : u.1.1 * k_K + u.2.1 / step < (u.1.1 + 1) * k_K := by
      rw [Nat.add_one_mul]; omega
    exact lt_of_lt_of_le h1 ((Nat.mul_le_mul_right k_K hq_lt).trans hqk_le)⟩
  let P_cons := partitionOfAdvice a
  have hub : exactFrontier T K ≤ c + h + g * Nat.ceil ((L : ℝ) / k_K) := by
    rw [hceil_eq]
    refine (exactFrontier_le_iff_finpartition T hK1).mpr ⟨P_cons, card_partitionOfAdvice_le a, ?_⟩
    intro C hC
    obtain ⟨hCne, r0, hr0⟩ := (mem_parts_partitionOfAdvice_iff a C).mp hC
    have hrk := stackedRank_hierarchy_cell T W0 G V hdecomp hind hc hh hg hCne
    obtain ⟨u₀, hu₀⟩ := hCne
    have hu₀_r : (a u₀).1 = r0.1 := by
      have hm : u₀ ∈ Finset.univ.filter (fun u ↦ a u = r0) := hr0 ▸ hu₀
      exact congrArg Fin.val (Finset.mem_filter.mp hm).2
    have hsame_fst : ∀ u ∈ C, u.1 = u₀.1 := fun u hu ↦ by
      have hm : u ∈ Finset.univ.filter (fun v ↦ a v = r0) := hr0 ▸ hu
      have hau : u.1.1 * k_K + u.2.1 / step = u₀.1.1 * k_K + u₀.2.1 / step := by
        simpa [a] using (congrArg Fin.val (Finset.mem_filter.mp hm).2).trans hu₀_r.symm
      have hdiv1 : u.2.1 / step < k_K :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_le u.2.2 (by rw [mul_comm]; exact hL_le))
      have hdiv2 : u₀.2.1 / step < k_K :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_le u₀.2.2 (by rw [mul_comm]; exact hL_le))
      have hj_eq : (u.1.1 * k_K + u.2.1 / step) / k_K = u.1.1 := by
        rw [mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hdiv1, add_zero]
      have hj0_eq : (u₀.1.1 * k_K + u₀.2.1 / step) / k_K = u₀.1.1 := by
        rw [mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hdiv2, add_zero]
      have hval : u.1.1 = u₀.1.1 := by rw [← hj_eq, ← hj0_eq, hau]
      exact Fin.ext hval
    have himg1 : (C.image Prod.fst).card = 1 := by
      have heq : C.image Prod.fst = {u₀.1} := by
        ext j
        simp only [Finset.mem_image, Finset.mem_singleton]
        exact ⟨fun ⟨u, hu, hj⟩ ↦ hj ▸ hsame_fst u hu, fun hj ↦ ⟨u₀, hu₀, hj.symm⟩⟩
      rw [heq, Finset.card_singleton]
    have hcard_le : C.card ≤ step := by
      have hsame_q : ∀ u ∈ C, u.2.1 / step = u₀.2.1 / step := fun u hu ↦ by
        have hm : u ∈ Finset.univ.filter (fun v ↦ a v = r0) := hr0 ▸ hu
        have hau : u.1.1 * k_K + u.2.1 / step = u₀.1.1 * k_K + u₀.2.1 / step := by
          simpa [a] using (congrArg Fin.val (Finset.mem_filter.mp hm).2).trans hu₀_r.symm
        have hfst : u.1.1 = u₀.1.1 := congrArg Fin.val (hsame_fst u hu)
        rw [hfst] at hau
        omega
      let t₀ := u₀.2.1 / step
      have himg_sub : C.image (fun u : Fin q × Fin L ↦ u.2.1) ⊆
          Finset.Ico (t₀ * step) ((t₀ + 1) * step) := by
        intro x hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        have hdiv : u.2.1 / step = t₀ := hsame_q u hu
        rw [Finset.mem_Ico]
        constructor
        · rw [← hdiv]; exact Nat.div_mul_le_self _ _
        · have hlt := Nat.lt_mul_div_succ u.2.1 hstep_pos
          rw [mul_comm, hdiv] at hlt
          exact hlt
      have hinj : Set.InjOn (fun u : Fin q × Fin L ↦ u.2.1) C := fun u₁ hu₁ u₂ hu₂ heq ↦
        Prod.ext ((hsame_fst u₁ hu₁).trans (hsame_fst u₂ hu₂).symm) (Fin.ext heq)
      calc C.card = (C.image (fun u : Fin q × Fin L ↦ u.2.1)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Ico (t₀ * step) ((t₀ + 1) * step)).card := Finset.card_le_card himg_sub
        _ = step := by rw [Nat.card_Ico]; ring_nf; omega
    rw [hrk, himg1, mul_one]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left g hcard_le) (c + h)
  refine le_antisymm hub ?_
  obtain ⟨P_opt, hP_card, hP_sup⟩ := exists_finpartition_exactFrontier T hK1
  by_cases hg0 : g = 0
  · subst hg0
    simp only [zero_mul, add_zero]
    let u₀ : Fin q × Fin L := (⟨0, hq⟩, ⟨0, hL⟩)
    obtain ⟨C, hC, hu₀C⟩ := P_opt.exists_mem (Finset.mem_univ u₀)
    have hCne : C.Nonempty := ⟨u₀, hu₀C⟩
    have hrk := stackedRank_hierarchy_cell T W0 G V hdecomp hind hc hh hg hCne
    have hfst_pos : 1 ≤ (C.image Prod.fst).card :=
      Finset.card_pos.mpr ⟨u₀.1, Finset.mem_image.mpr ⟨u₀, hu₀C, rfl⟩⟩
    have hle : c + h ≤ stackedRank T C := by
      rw [hrk, zero_mul, add_zero]
      have : h ≤ h * (C.image Prod.fst).card := Nat.le_mul_of_pos_right h hfst_pos
      omega
    exact hle.trans (hP_sup ▸ Finset.le_sup (f := fun D ↦ stackedRank T D) hC)
  · have hg1 : 1 ≤ g := Nat.pos_of_ne_zero hg0
    have hceil_le_L : step ≤ L := ceil_div_le_of_le_mul_loc hk_pos (by
      calc L = 1 * L := (one_mul L).symm
        _ ≤ k_K * L := Nat.mul_le_mul_right L hk_pos
        _ = L * k_K := mul_comm _ _)
    have hopt_le_c2h : exactFrontier T K ≤ c + 2 * h := by
      have h1 := hub
      rw [hceil_eq] at h1
      change exactFrontier T K ≤ c + h + g * step at h1
      have h2 : g * step ≤ h := (Nat.mul_le_mul_left g hceil_le_L).trans hge
      omega
    have hno_mix : ∀ C ∈ P_opt.parts, (C.image Prod.fst).card = 1 := fun C hC ↦ by
      have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr (P_opt.ne_bot hC)
      obtain ⟨u₀, hu₀⟩ := hCne
      have hge1 : 1 ≤ (C.image Prod.fst).card :=
        Finset.card_pos.mpr ⟨u₀.1, Finset.mem_image.mpr ⟨u₀, hu₀, rfl⟩⟩
      have hle1 : (C.image Prod.fst).card ≤ 1 := by
        by_contra! hgt1
        have hfst2 : 2 ≤ (C.image Prod.fst).card := hgt1
        have hC2 : 2 ≤ C.card := hfst2.trans Finset.card_image_le
        have hrk := stackedRank_hierarchy_cell T W0 G V hdecomp hind hc hh hg ⟨u₀, hu₀⟩
        have hrk_le : stackedRank T C ≤ c + 2 * h :=
          (hP_sup ▸ Finset.le_sup (f := fun D ↦ stackedRank T D) hC).trans hopt_le_c2h
        have h2h : 2 * h ≤ h * (C.image Prod.fst).card := by
          rw [mul_comm 2 h]; exact Nat.mul_le_mul_left h hfst2
        have h2g : 2 * g ≤ g * C.card := (mul_comm 2 g) ▸ Nat.mul_le_mul_left g hC2
        omega
      exact le_antisymm hle1 hge1
    let P_fam : Fin q → Finset (Finset (Fin q × Fin L)) :=
      fun j ↦ P_opt.parts.filter (fun C ↦ j ∈ C.image Prod.fst)
    have hfam_disj : Pairwise (fun j₁ j₂ ↦ Disjoint (P_fam j₁) (P_fam j₂)) := by
      intro j₁ j₂ hjne
      rw [Finset.disjoint_left]
      intro C hC₁ hC₂
      rw [Finset.mem_filter] at hC₁ hC₂
      have hcard1 := hno_mix C hC₁.1
      obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard1
      have h1 : j₁ ∈ ({j₀} : Finset (Fin q)) := hj₀ ▸ hC₁.2
      have h2 : j₂ ∈ ({j₀} : Finset (Fin q)) := hj₀ ▸ hC₂.2
      exact hjne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)
    have hsum_fam : ∑ j : Fin q, (P_fam j).card ≤ K := by
      calc ∑ j : Fin q, (P_fam j).card
          = (Finset.univ.biUnion P_fam).card :=
            (Finset.card_biUnion fun j₁ _ j₂ _ hne ↦ hfam_disj hne).symm
        _ ≤ P_opt.parts.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun j _ ↦
            Finset.filter_subset _ _)
        _ ≤ K := hP_card
    have hex_j0 : ∃ j₀ : Fin q, (P_fam j₀).card ≤ k_K := by
      by_contra! hgt
      have hsum_gt : q * (k_K + 1) ≤ ∑ j : Fin q, (P_fam j).card := by
        calc q * (k_K + 1) = ∑ _j : Fin q, (k_K + 1) := by simp
          _ ≤ ∑ j : Fin q, (P_fam j).card := Finset.sum_le_sum fun j _ ↦ hgt j
      rw [hk_eq] at hsum_gt
      have hdiv_lt : K < q * (K / q + 1) := by
        rw [Nat.mul_add, mul_one]
        have := Nat.lt_mul_div_succ K hq
        omega
      omega
    obtain ⟨j₀, hj₀_le⟩ := hex_j0
    have hj₀_cover : (Finset.univ : Finset (Fin L)).image (fun ℓ ↦ (j₀, ℓ)) ⊆
        (P_fam j₀).biUnion id := by
      intro u hu
      obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨C, hC, huC⟩ := P_opt.exists_mem (Finset.mem_univ (j₀, ℓ))
      refine Finset.mem_biUnion.mpr ⟨C, ?_, huC⟩
      exact Finset.mem_filter.mpr ⟨hC, Finset.mem_image.mpr ⟨(j₀, ℓ), huC, rfl⟩⟩
    have hj₀_ne : (P_fam j₀).Nonempty := by
      obtain ⟨C, hC, huC⟩ := P_opt.exists_mem (Finset.mem_univ (j₀, ⟨0, hL⟩))
      exact ⟨C, Finset.mem_filter.mpr ⟨hC, Finset.mem_image.mpr ⟨(j₀, ⟨0, hL⟩), huC, rfl⟩⟩⟩
    obtain ⟨C₀, hC₀_fam, hC₀_max⟩ := Finset.exists_mem_eq_sup (P_fam j₀) hj₀_ne Finset.card
    have hL_le_sum : L ≤ ∑ C ∈ P_fam j₀, C.card := by
      calc L = ((Finset.univ : Finset (Fin L)).image (fun ℓ ↦ (j₀, ℓ))).card := by
            rw [Finset.card_image_of_injective _ (fun a b h ↦ by cases h; rfl), Finset.card_univ,
              Fintype.card_fin]
        _ ≤ ((P_fam j₀).biUnion id).card := Finset.card_le_card hj₀_cover
        _ ≤ ∑ C ∈ P_fam j₀, C.card := Finset.card_biUnion_le
    have hL_le_mul : L ≤ k_K * C₀.card := by
      calc L ≤ ∑ C ∈ P_fam j₀, C.card := hL_le_sum
        _ ≤ ∑ _C ∈ P_fam j₀, C₀.card :=
            Finset.sum_le_sum fun C hC ↦ (Finset.le_sup hC).trans hC₀_max.le
        _ = (P_fam j₀).card * C₀.card := by simp
        _ ≤ k_K * C₀.card := Nat.mul_le_mul_right C₀.card hj₀_le
    have hceil_le_C0 : Nat.ceil ((L : ℝ) / k_K) ≤ C₀.card := by
      rw [hceil_eq]
      exact ceil_div_le_of_le_mul_loc hk_pos (by rw [mul_comm]; exact hL_le_mul)
    have hC₀_part : C₀ ∈ P_opt.parts := (Finset.mem_filter.mp hC₀_fam).1
    have hC₀_ne : C₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr (P_opt.ne_bot hC₀_part)
    have hrk₀ := stackedRank_hierarchy_cell T W0 G V hdecomp hind hc hh hg hC₀_ne
    have hfst₀ : (C₀.image Prod.fst).card = 1 := hno_mix C₀ hC₀_part
    have hle_fin : c + h + g * Nat.ceil ((L : ℝ) / k_K) ≤ stackedRank T C₀ := by
      rw [hrk₀, hfst₀, mul_one]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left g hceil_le_C0) (c + h)
    exact hle_fin.trans (hP_sup ▸ Finset.le_sup (f := fun D ↦ stackedRank T D) hC₀_part)

/-- Joint no-advice rank (`K = 1`) for a two-level task hierarchy:
$p^*(1) = c + q h + q L g$. -/
theorem exactFrontier_hierarchy_total {n q L c h g : ℕ} (hq : 1 ≤ q) (hL : 1 ≤ L)
    {r : Fin q × Fin L → ℕ}
    (T : ∀ u : Fin q × Fin L, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (W0 : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (G : Fin q → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (V : Fin q × Fin L → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hdecomp : ∀ j ℓ, rowSpace (T (j, ℓ)) = W0 ⊔ G j ⊔ V (j, ℓ))
    (hind : iSupIndep (fun s : Option (Fin q ⊕ (Fin q × Fin L)) ↦
      match s with
      | none => W0
      | some (.inl j) => G j
      | some (.inr u) => V u))
    (hc : Module.finrank ℝ W0 = c)
    (hh : ∀ j : Fin q, Module.finrank ℝ (G j) = h)
    (hg : ∀ u : Fin q × Fin L, Module.finrank ℝ (V u) = g) :
    exactFrontier T 1 = c + q * h + (q * L) * g := by
  classical
  have : Nonempty (Fin q × Fin L) := ⟨(⟨0, hq⟩, ⟨0, hL⟩)⟩
  let P0 := Finpartition.indiscrete
    (Finset.univ_nonempty (α := Fin q × Fin L) |>.ne_empty :
      (Finset.univ : Finset (Fin q × Fin L)) ≠ ⊥)
  have h1 : exactFrontier T 1 = stackedRank T Finset.univ := by
    refine le_antisymm ?_ ?_
    · refine (exactFrontier_le_iff_finpartition T le_rfl).mpr ⟨P0, by simp [P0], fun C hC ↦ ?_⟩
      simp only [P0, Finpartition.indiscrete_parts, Finset.mem_singleton] at hC
      subst hC; exact le_rfl
    · obtain ⟨P, hcard, hsup⟩ := exists_finpartition_exactFrontier T le_rfl
      have hPne : P.parts.Nonempty := by
        obtain ⟨C, hC, _⟩ := P.exists_mem (Finset.mem_univ (⟨0, hq⟩, ⟨0, hL⟩))
        exact ⟨C, hC⟩
      have hP1 : P.parts.card = 1 :=
        le_antisymm hcard (Finset.card_pos.mpr hPne)
      obtain ⟨C₀, hC₀⟩ := Finset.card_eq_one.mp hP1
      have hsupC : C₀ = Finset.univ := by
        have := P.sup_parts
        rw [hC₀, Finset.sup_singleton] at this
        exact this
      have hC₀_mem : C₀ ∈ P.parts := hC₀ ▸ Finset.mem_singleton_self C₀
      rw [← hsupC, ← hsup]
      exact Finset.le_sup (f := fun D ↦ stackedRank T D) hC₀_mem
  rw [h1, stackedRank_hierarchy_cell T W0 G V hdecomp hind hc hh hg Finset.univ_nonempty]
  have himg : ((Finset.univ : Finset (Fin q × Fin L)).image Prod.fst) = Finset.univ := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(j, ⟨0, hL⟩), rfl⟩⟩
  rw [himg, Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  ring

end HierarchyFrontier

end Papers.arxiv_2609_21523
