module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson and Alexander Knop,
   "Supercritical Tradeoff Between Size and Depth for Resolution over Parities",
   lipics-itcs-2026-81, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.81. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_81.ResXor
public import Papers.lipics_itcs_2026_81.Closure
public import Papers.lipics_itcs_2026_81.SubspaceTransversal
public import Mathlib.Data.Finset.SymmDiff

/-!
# Coverable Sets and Amortized Closure (`tildeCl`)

This module formalizes coverable sets (`IsCoverable`), greedy prefix optimality, and
amortized closure (`amortizedClosure`, `Lemmas 8(3), 9, 10, 11`) of `lipics-itcs-2026-81`.
-/

public section

namespace Papers.lipics_itcs_2026_81

open Cslib.Logic.PL

/-! ### Coverable Sets and Amortized Closure (`tildeCl`) -/

section AmortizedClosure

variable {V : Type*} {ℓ : ℕ}

/-- A block subset `A : Finset V` is **coverable** w.r.t. `F` if one can choose a column
`colVec F (a, j a) ∈ M_a` from each block `a ∈ A` so that they are linearly independent. -/
@[expose] def IsCoverable (F : Set (LinearForm (V × Fin ℓ))) (A : Finset V) : Prop :=
  ∃ j : A → Fin ℓ, LinearIndependent (ZMod 2) (fun a => colVec F (a.1, j a))

theorem isCoverable_empty (F : Set (LinearForm (V × Fin ℓ))) : IsCoverable F ∅ :=
  ⟨fun a => (Finset.notMem_empty a.1 a.2).elim, linearIndependent_empty_type⟩

theorem IsCoverable.mono {F : Set (LinearForm (V × Fin ℓ))} {A B : Finset V}
    (hAB : A ⊆ B) (hB : IsCoverable F B) : IsCoverable F A := by
  obtain ⟨j, hj⟩ := hB
  refine ⟨fun a => j ⟨a.1, hAB a.2⟩, ?_⟩
  exact hj.comp (fun a : A => (⟨a.1, hAB a.2⟩ : B)) fun _ _ h =>
    Subtype.ext (congrArg (Subtype.val : B → V) h)

private theorem linearIndependent_replace {K E A : Type*} [DivisionRing K] [AddCommGroup E]
    [Module K E] [DecidableEq A] {v : A → E} (hv : LinearIndependent K v) (a₀ : A) {w : E}
    (hw : w ∉ Submodule.span K (v '' {b : A | b ≠ a₀})) :
    LinearIndependent K (Function.update v a₀ w) := by
  rw [linearIndependent_iff'] at hv ⊢
  intro s g hrel a ha
  by_cases hga0 : a₀ ∈ s ∧ g a₀ ≠ 0
  · exfalso
    rcases hga0 with ⟨ha0s, hne⟩
    have hsum := congrArg (-(g a₀)⁻¹ • ·) hrel
    rw [smul_zero, Finset.smul_sum,
      ← Finset.add_sum_erase s (fun b => -(g a₀)⁻¹ • (g b • Function.update v a₀ w b)) ha0s]
      at hsum
    have hupd : Function.update v a₀ w a₀ = w := Function.update_self a₀ w v
    rw [hupd, smul_smul, neg_mul, inv_mul_cancel₀ hne, neg_one_smul] at hsum
    have hweq : w = ∑ b ∈ s.erase a₀, (-(g a₀)⁻¹ * g b) • v b := by
      have hsub := eq_sub_of_add_eq' hsum
      rw [zero_sub, neg_neg] at hsub
      rw [← hsub]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hbne : b ≠ a₀ := (Finset.mem_erase.1 hb).1
      rw [Function.update_of_ne hbne, smul_smul]
    apply hw
    rw [hweq]
    refine Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨b, (Finset.mem_erase.1 hb).1, rfl⟩
  · have hsum : ∑ b ∈ s, g b • v b = 0 := by
      rw [← hrel]
      refine Finset.sum_congr rfl fun b hb => ?_
      by_cases hb0 : b = a₀
      · subst hb0
        have hg0 : g b = 0 := by
          by_contra hne
          exact hga0 ⟨hb, hne⟩
        simp [hg0]
      · rw [Function.update_of_ne hb0]
    exact hv s g hsum a ha

private theorem replace_subspace_with_generators {K E A ι : Type*} [DivisionRing K] [AddCommGroup E]
    [Module K E] {gen : A → ι → E} {v : A → E}
    (hv_mem : ∀ a : A, v a ∈ Submodule.span K (Set.range (gen a)))
    (hv_ind : LinearIndependent K v) (T : Finset A) :
    ∃ v' : A → E, (∀ a ∈ T, ∃ i : ι, v' a = gen a i) ∧ (∀ a ∉ T, v' a = v a) ∧
      LinearIndependent K v' := by
  classical
  induction T using Finset.induction with
  | empty => exact ⟨v, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ => rfl, hv_ind⟩
  | @insert a₀ s hna₀ ih =>
    obtain ⟨v', hvs, hvn, hv'_ind⟩ := ih
    have hv'_a₀ : v' a₀ ∈ Submodule.span K (Set.range (gen a₀)) := by
      rw [hvn a₀ hna₀]; exact hv_mem a₀
    have hnot : ∃ i : ι, gen a₀ i ∉ Submodule.span K (v' '' {b : A | b ≠ a₀}) := by
      by_contra hall
      push Not at hall
      have hle : Submodule.span K (Set.range (gen a₀)) ≤
          Submodule.span K (v' '' {b : A | b ≠ a₀}) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hall i
      exact hv'_ind.notMem_span_image (by simp) (hle hv'_a₀)
    obtain ⟨i₀, hi₀⟩ := hnot
    refine ⟨Function.update v' a₀ (gen a₀ i₀), ?_, ?_, linearIndependent_replace hv'_ind a₀ hi₀⟩
    · intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha'
      · exact ⟨i₀, Function.update_self _ _ _⟩
      · have hne : a ≠ a₀ := fun heq => hna₀ (heq ▸ ha')
        rw [Function.update_of_ne hne]
        exact hvs a ha'
    · intro a ha
      have hne : a ≠ a₀ := fun heq => ha (heq ▸ Finset.mem_insert_self _ _)
      have hns : a ∉ s := fun hs => ha (Finset.mem_insert_of_mem hs)
      rw [Function.update_of_ne hne, hvn a hns]

theorem isCoverable_iff_isSubspaceCoverable (F : Set (LinearForm (V × Fin ℓ))) (A : Finset V) :
    IsCoverable F A ↔ IsSubspaceCoverable A (blockSpan F) := by
  classical
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨fun a => colVec F (a.1, j a), fun a => colVec_mem_blockSpan F _ _, hj⟩
  · rintro ⟨v, hv_mem, hv_ind⟩
    obtain ⟨v', hv'_col, _, hv'_ind⟩ :=
      replace_subspace_with_generators (gen := fun a : A => fun j : Fin ℓ => colVec F (a.1, j))
        hv_mem hv_ind Finset.univ
    choose j hj using fun a : A => hv'_col a (Finset.mem_univ a)
    refine ⟨j, ?_⟩
    have hfun : (fun a : A => colVec F (a.1, j a)) = v' := funext fun a => (hj a).symm
    rwa [hfun]

theorem isCoverable_iff_rado [Finite V] (F : Set (LinearForm (V × Fin ℓ))) (A : Finset V) :
    IsCoverable F A ↔ ∀ T ⊆ A, T.card ≤ Module.finrank (ZMod 2) ↥(T.sup (blockSpan F)) := by
  rw [isCoverable_iff_isSubspaceCoverable]
  exact isSubspaceCoverable_iff_rado

theorem IsCoverable.rado [Finite V] {F : Set (LinearForm (V × Fin ℓ))} {A : Finset V}
    (h : IsCoverable F A) :
    ∀ T ⊆ A, T.card ≤ Module.finrank (ZMod 2) ↥(T.sup (blockSpan F)) :=
  (isCoverable_iff_rado F A).1 h

theorem IsCoverable.augment [Finite V] [DecidableEq V] {F : Set (LinearForm (V × Fin ℓ))}
    {A B : Finset V} (hA : IsCoverable F A) (hB : IsCoverable F B) (hcard : A.card < B.card) :
    ∃ x ∈ B \ A, IsCoverable F (insert x A) := by
  simp only [isCoverable_iff_isSubspaceCoverable] at hA hB ⊢
  exact hA.augment hB hcard

private theorem isCoverable_augment_to [Finite V] [DecidableEq V]
    {F : Set (LinearForm (V × Fin ℓ))} {A B : Finset V}
    (hA : IsCoverable F A) (hB : IsCoverable F B) (k : ℕ) (hkA : A.card ≤ k) (hkB : k ≤ B.card) :
    ∃ C, A ⊆ C ∧ C ⊆ A ∪ B ∧ IsCoverable F C ∧ C.card = k := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hkA
  induction m generalizing A with
  | zero => exact ⟨A, Finset.Subset.rfl, Finset.subset_union_left, hA, by omega⟩
  | succ m ih =>
    have hlt : A.card < B.card := by omega
    obtain ⟨x, hx, hins⟩ := hA.augment hB hlt
    have hxB : x ∈ B := (Finset.mem_sdiff.1 hx).1
    have hxnA : x ∉ A := (Finset.mem_sdiff.1 hx).2
    have hm' : k = (insert x A).card + m := by
      rw [Finset.card_insert_of_notMem hxnA]; omega
    obtain ⟨C, hAC, hCAB, hCcov, hCcard⟩ := ih hins (by omega) hm'
    have hsub_union : insert x A ∪ B ⊆ A ∪ B := by
      intro y hy
      rcases Finset.mem_union.1 hy with hy | hy
      · rcases Finset.mem_insert.1 hy with rfl | hyA
        · exact Finset.mem_union_right _ hxB
        · exact Finset.mem_union_left _ hyA
      · exact Finset.mem_union_right _ hy
    exact ⟨C, (Finset.subset_insert x A).trans hAC, hCAB.trans hsub_union, hCcov, hCcard⟩

theorem IsCoverable.of_span_le {F₁ F₂ : Set (LinearForm (V × Fin ℓ))}
    (hsub : Submodule.span (ZMod 2) F₁ ≤ Submodule.span (ZMod 2) F₂)
    {A : Finset V} (h : IsCoverable F₁ A) : IsCoverable F₂ A := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j, ?_⟩
  rw [linearIndependent_iff'] at hj ⊢
  intro s g hrel a ha
  apply hj s g _ a ha
  have hmap := congrArg (dualRestrict hsub) hrel
  rw [map_zero, map_sum] at hmap
  simpa only [map_smul, dualRestrict_colVec] using hmap

theorem isCoverable_extract_of_span_le [Finite V] {F₁ F₂ : Set (LinearForm (V × Fin ℓ))}
    (hsub : Submodule.span (ZMod 2) F₁ ≤ Submodule.span (ZMod 2) F₂)
    (hk : Module.finrank (ZMod 2) ↥(LinearMap.ker (dualRestrict hsub)) ≤ 1)
    {A : Finset V} (h : IsCoverable F₂ A) :
    ∃ A₀ ⊆ A, IsCoverable F₁ A₀ ∧ A.card ≤ A₀.card + 1 := by
  classical
  obtain ⟨j, hj⟩ := h
  let π := dualRestrict hsub
  let span₂ := Submodule.span (ZMod 2) (Set.range fun a : A => colVec F₂ (a.1, j a))
  have hr2 : Module.finrank (ZMod 2) span₂ = A.card := by
    rw [finrank_span_eq_card hj, Fintype.card_coe]
  let π_res := π.domRestrict span₂
  have hker_eq : LinearMap.ker π_res = (LinearMap.ker π).comap span₂.subtype := by
    ext ⟨x, hx⟩; rfl
  have hker_le : Module.finrank (ZMod 2) ↥(LinearMap.ker π_res) ≤ 1 := by
    rw [hker_eq]
    have hle : ((LinearMap.ker π).comap span₂.subtype).map span₂.subtype ≤ LinearMap.ker π := by
      rintro y ⟨x, hx, rfl⟩; exact hx
    calc Module.finrank (ZMod 2) ↥((LinearMap.ker π).comap span₂.subtype)
        ≤ Module.finrank (ZMod 2) ↥(((LinearMap.ker π).comap span₂.subtype).map span₂.subtype) :=
          (Submodule.finrank_map_subtype_eq span₂ _).symm.le
      _ ≤ Module.finrank (ZMod 2) ↥(LinearMap.ker π) := Submodule.finrank_mono hle
      _ ≤ 1 := hk
  have hrk : Module.finrank (ZMod 2) ↥(LinearMap.range π_res) +
      Module.finrank (ZMod 2) ↥(LinearMap.ker π_res) = Module.finrank (ZMod 2) span₂ :=
    LinearMap.finrank_range_add_finrank_ker π_res
  let cols₁ : Set (Module.Dual (ZMod 2) (Submodule.span (ZMod 2) F₁)) :=
    Set.range fun a : A => colVec F₁ (a.1, j a)
  have hrng_eq : LinearMap.range π_res = Submodule.span (ZMod 2) cols₁ := by
    have h1 : LinearMap.range π_res = span₂.map π := by
      ext y
      simp only [π_res, LinearMap.mem_range, LinearMap.domRestrict_apply, Submodule.mem_map,
        Subtype.exists]
      exact ⟨fun ⟨x, hx, hxy⟩ => ⟨x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ => ⟨x, hx, hxy⟩⟩
    rw [h1]
    dsimp only [span₂]
    rw [Submodule.map_span, ← Set.range_comp]
    simp [cols₁, π, Function.comp_def]
  obtain ⟨B, hB_sub, hB_span, hB_ind⟩ := exists_linearIndependent (ZMod 2) cols₁
  have hB_fin : Finite B := Set.Finite.to_subtype ((Set.finite_range _).subset hB_sub)
  let _ : Fintype B := Fintype.ofFinite B
  have hB_card : Fintype.card B = Module.finrank (ZMod 2) ↥(LinearMap.range π_res) := by
    have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (Subtype.val : B → _))) =
        Fintype.card B := finrank_span_eq_card hB_ind
    rw [Subtype.range_coe, hB_span, ← hrng_eq] at h1
    exact h1.symm
  have hpick : ∀ x : B, ∃ a : A, colVec F₁ (a.1, j a) = x.1 := fun x => hB_sub x.2
  choose a_of ha_of using hpick
  have ha_inj : Function.Injective (fun x : B => (a_of x).1) := fun x₁ x₂ heq =>
    Subtype.ext (by rw [← ha_of x₁, ← ha_of x₂, Subtype.ext heq])
  let A₀ : Finset V := (Finset.univ : Finset B).image (fun x => (a_of x).1)
  have hA₀_sub : A₀ ⊆ A := Finset.image_subset_iff.2 fun x _ => (a_of x).2
  have hA₀_card : A₀.card = Fintype.card B := by
    rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ]
  have hex : ∀ a : A₀, ∃ x : B, (a_of x).1 = a.1 := fun a => by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.1 a.2
    exact ⟨x, hx⟩
  choose x_of hx_of using hex
  have hx_inj : Function.Injective x_of := fun a₁ a₂ heq =>
    Subtype.ext (by rw [← hx_of a₁, ← hx_of a₂, heq])
  refine ⟨A₀, hA₀_sub, ⟨fun a => j ⟨a.1, hA₀_sub a.2⟩, ?_⟩, by omega⟩
  have hcol : ∀ a : A₀, colVec F₁ (a.1, j ⟨a.1, hA₀_sub a.2⟩) = (x_of a).1 := fun a => by
    have hax : a_of (x_of a) = ⟨a.1, hA₀_sub a.2⟩ := Subtype.ext (hx_of a)
    rw [← ha_of (x_of a)]
    congr 2
    · exact (hx_of a).symm
    · exact congrArg j hax.symm
  have hcomp : (fun a : A₀ => colVec F₁ (a.1, j ⟨a.1, hA₀_sub a.2⟩)) =
      (fun x : B => (x : Module.Dual (ZMod 2) (Submodule.span (ZMod 2) F₁))) ∘ x_of :=
    funext hcol
  rw [hcomp]
  exact hB_ind.comp x_of hx_inj

section WithLinearOrder

variable [Fintype V] [LinearOrder V]

/-- Number of elements strictly smaller than `v` in `V`. -/
def posLT (v : V) : ℕ :=
  (Finset.univ.filter (· < v)).card

theorem posLT_strictMono {u v : V} (h : u < v) : posLT u < posLT v := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.trans h
  · intro heq
    have hu : u ∈ Finset.univ.filter (· < v) := Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    rw [← heq] at hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact lt_irrefl u hu

/-- Binary weight `∑ a ∈ A, 2 ^ (posLT a)` encoding the `⪯` order on `Finset V`. -/
def setWeight (A : Finset V) : ℕ :=
  ∑ a ∈ A, 2 ^ posLT a

private theorem sum_pow_two_lt {s : Finset V} {m : V} (hm : ∀ x ∈ s, x < m) :
    setWeight s < 2 ^ posLT m := by
  have hinj : Set.InjOn posLT (s : Set V) := fun x _ y _ hxy => by
    rcases lt_trichotomy x y with h | rfl | h
    · exact absurd hxy (posLT_strictMono h).ne
    · rfl
    · exact absurd hxy (posLT_strictMono h).ne'
  have hsum : setWeight s = ∑ k ∈ s.image posLT, 2 ^ k :=
    (Finset.sum_image (f := fun k => 2 ^ k) hinj).symm
  rw [hsum]
  have hsub : s.image posLT ⊆ Finset.range (posLT m) := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hk
    exact Finset.mem_range.2 (posLT_strictMono (hm x hx))
  calc ∑ k ∈ s.image posLT, 2 ^ k
      ≤ ∑ k ∈ Finset.range (posLT m), 2 ^ k := Finset.sum_le_sum_of_subset hsub
    _ < 2 ^ posLT m := by
      have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range n, 2 ^ k < 2 ^ n := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
      exact hgeom (posLT m)

/-- `A ≺ B` iff the largest element of `symmDiff A B` lies in `B`. -/
def precOrder [DecidableEq V] (A B : Finset V) : Prop :=
  A ≠ B ∧ ∃ h : (symmDiff A B).Nonempty, (symmDiff A B).max' h ∈ B

theorem precOrder_iff_setWeight_lt [DecidableEq V] {A B : Finset V} :
    precOrder A B ↔ setWeight A < setWeight B := by
  have hsplit : ∀ X Y : Finset V, setWeight X = setWeight (X ∩ Y) + setWeight (X \ Y) :=
    fun X Y => by
    have hdisj : Disjoint (X ∩ Y) (X \ Y) := Finset.disjoint_left.2 fun a h1 h2 =>
      (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 h1).2
    have hunion : X = X ∩ Y ∪ X \ Y := by
      ext a; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [setWeight, setWeight, setWeight, ← Finset.sum_union hdisj, ← hunion]
  have hAB : setWeight A = setWeight (A ∩ B) + setWeight (A \ B) := hsplit A B
  have hBA : setWeight B = setWeight (A ∩ B) + setWeight (B \ A) := by
    rw [Finset.inter_comm]; exact hsplit B A
  constructor
  · rintro ⟨_, hne, hmB⟩
    let m := (symmDiff A B).max' hne
    have hm_notA : m ∉ A := fun hmA => by
      have hmem := (symmDiff A B).max'_mem hne
      rw [Finset.mem_symmDiff] at hmem
      rcases hmem with ⟨_, hn⟩ | ⟨_, hn⟩ <;> contradiction
    have hm_in : m ∈ B \ A := Finset.mem_sdiff.2 ⟨hmB, hm_notA⟩
    have hlt_all : ∀ x ∈ A \ B, x < m := fun x hx => by
      have hxs : x ∈ symmDiff A B := Finset.mem_symmDiff.2 (Or.inl (Finset.mem_sdiff.1 hx))
      have hle : x ≤ m := Finset.le_max' _ _ hxs
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact absurd (Finset.mem_sdiff.1 hx).1 hm_notA
      · exact hlt
    have hlt_w : setWeight (A \ B) < 2 ^ posLT m := sum_pow_two_lt hlt_all
    have hge_w : 2 ^ posLT m ≤ setWeight (B \ A) :=
      Finset.single_le_sum (f := fun x => 2 ^ posLT x) (fun _ _ => Nat.zero_le _) hm_in
    omega
  · intro hlt
    have hne_ab : A ≠ B := fun heq => by subst heq; exact lt_irrefl _ hlt
    have hne : (symmDiff A B).Nonempty := Finset.symmDiff_nonempty.2 hne_ab
    refine ⟨hne_ab, hne, ?_⟩
    by_contra hm_notB
    have hmem := (symmDiff A B).max'_mem hne
    rw [Finset.mem_symmDiff] at hmem
    have hmA : (symmDiff A B).max' hne ∈ A \ B := by
      rcases hmem with h | ⟨hB, _⟩
      · exact Finset.mem_sdiff.2 h
      · exact absurd hB hm_notB
    have hlt_all : ∀ x ∈ B \ A, x < (symmDiff A B).max' hne := fun x hx => by
      have hxs : x ∈ symmDiff A B := Finset.mem_symmDiff.2 (Or.inr (Finset.mem_sdiff.1 hx))
      have hle : x ≤ (symmDiff A B).max' hne := Finset.le_max' _ _ hxs
      rcases eq_or_lt_of_le hle with heq | hlt'
      · exfalso; exact hm_notB (heq ▸ (Finset.mem_sdiff.1 hx).1)
      · exact hlt'
    have hlt_w : setWeight (B \ A) < 2 ^ posLT ((symmDiff A B).max' hne) := sum_pow_two_lt hlt_all
    have hge_w : 2 ^ posLT ((symmDiff A B).max' hne) ≤ setWeight (A \ B) :=
      Finset.single_le_sum (f := fun x => 2 ^ posLT x) (fun _ _ => Nat.zero_le _) hmA
    omega

theorem setWeight_injective : Function.Injective (setWeight : Finset V → ℕ) := by
  classical
  intro A B heq
  by_contra hne
  have hne_sym : (symmDiff A B).Nonempty := Finset.symmDiff_nonempty.2 hne
  have hmem := (symmDiff A B).max'_mem hne_sym
  rw [Finset.mem_symmDiff] at hmem
  rcases hmem with ⟨hmA, _⟩ | ⟨hmB, _⟩
  · have hprec : precOrder B A := ⟨Ne.symm hne, by
      refine ⟨by rwa [symmDiff_comm], ?_⟩
      simpa [symmDiff_comm] using hmA⟩
    have := precOrder_iff_setWeight_lt.1 hprec
    omega
  · have hprec : precOrder A B := ⟨hne, hne_sym, hmB⟩
    have := precOrder_iff_setWeight_lt.1 hprec
    omega

/-- **Amortized closure** `tildeCl(F)` (`\widetilde{Cl}(F)`): the unique `⪯`-maximal coverable
subset of `V`. -/
@[expose] noncomputable def amortizedClosure (F : Set (LinearForm (V × Fin ℓ))) : Finset V := by
  classical
  let covs : Finset (Finset V) := Finset.univ.filter (IsCoverable F)
  have hne : covs.Nonempty := ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, isCoverable_empty F⟩⟩
  exact Classical.choose (covs.exists_max_image setWeight hne)

theorem amortizedClosure_isCoverable (F : Set (LinearForm (V × Fin ℓ))) :
    IsCoverable F (amortizedClosure F) := by
  classical
  dsimp only [amortizedClosure]
  have hspec := Classical.choose_spec
    ((Finset.univ.filter (IsCoverable F)).exists_max_image setWeight
      ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, isCoverable_empty F⟩⟩)
  exact (Finset.mem_filter.1 hspec.1).2

theorem setWeight_le_amortizedClosure {F : Set (LinearForm (V × Fin ℓ))} {A : Finset V}
    (hA : IsCoverable F A) : setWeight A ≤ setWeight (amortizedClosure F) := by
  classical
  dsimp only [amortizedClosure]
  have hspec := Classical.choose_spec
    ((Finset.univ.filter (IsCoverable F)).exists_max_image setWeight
      ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, isCoverable_empty F⟩⟩)
  exact hspec.2 A (Finset.mem_filter.2 ⟨Finset.mem_univ A, hA⟩)

theorem amortizedClosure_max [DecidableEq V] {F : Set (LinearForm (V × Fin ℓ))} {A : Finset V}
    (hA : IsCoverable F A) (hne : A ≠ amortizedClosure F) :
    precOrder A (amortizedClosure F) := by
  rw [precOrder_iff_setWeight_lt]
  exact lt_of_le_of_ne (setWeight_le_amortizedClosure hA) fun h =>
    hne (setWeight_injective h)

/-- **Lemma 9**: `|tildeCl(F)| ≤ dim⟨F⟩`. -/
theorem lemma9_amortizedClosure_card_le (F : Set (LinearForm (V × Fin ℓ))) :
    (amortizedClosure F).card ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) F) := by
  obtain ⟨j, hj⟩ := amortizedClosure_isCoverable F
  calc (amortizedClosure F).card
      = Fintype.card (amortizedClosure F) := (Fintype.card_coe _).symm
    _ = Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
          (Set.range fun a : amortizedClosure F => colVec F (a.1, j a))) := by
        simpa using (finrank_span_eq_card hj).symm
    _ ≤ Module.finrank (ZMod 2) (Module.Dual (ZMod 2) (Submodule.span (ZMod 2) F)) :=
        Submodule.finrank_le _
    _ = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) F) :=
        Subspace.dual_finrank_eq

private theorem setWeight_insert_gt_of_lt {B : Finset V} {x : V} (hx : x ∉ B) :
    setWeight B < setWeight (insert x (B.filter (x < ·))) := by
  let Bgt := B.filter (x < ·)
  let Blt := B.filter (· < x)
  have hB_split : B = Bgt ∪ Blt := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, Bgt, Blt]
    constructor
    · intro hy
      rcases lt_trichotomy y x with h | rfl | h
      · exact Or.inr ⟨hy, h⟩
      · exact absurd hy hx
      · exact Or.inl ⟨hy, h⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  have hdisj : Disjoint Bgt Blt := Finset.disjoint_left.2 fun y h1 h2 =>
    lt_asymm (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
  have hwB : setWeight B = setWeight Bgt + setWeight Blt := by
    rw [hB_split, setWeight, Finset.sum_union hdisj]; rfl
  have hx_nBgt : x ∉ Bgt := fun h => hx (Finset.mem_filter.1 h).1
  have hw_ins : setWeight (insert x Bgt) = 2 ^ posLT x + setWeight Bgt := by
    rw [setWeight, Finset.sum_insert hx_nBgt]; rfl
  have hlt_Blt : setWeight Blt < 2 ^ posLT x :=
    sum_pow_two_lt fun y hy => (Finset.mem_filter.1 hy).2
  dsimp only [Bgt] at hwB hw_ins
  omega

omit [LinearOrder V] in
/-- Key structural bridge for Lemmas 10 and 12: if `S = closure F`, `A_I ⊆ univ \ S` is a safe
basis of `(univ \ S).sup (blockSpan F)`, then `S` is coverable modulo `W_I` and `A_I ∪ S` is
`F`-coverable. -/
theorem safe_basis_union_closure_isCoverable [DecidableEq V] (F : Set (LinearForm (V × Fin ℓ))) :
    ∃ (A_I : Finset V) (_ : A_I ⊆ Finset.univ \ closure F) (j_I : A_I → Fin ℓ),
      LinearIndependent (ZMod 2) (fun a => colVec F (a.1, j_I a)) ∧
      Submodule.span (ZMod 2) (Set.range fun a : A_I => colVec F (a.1, j_I a)) =
        (Finset.univ \ closure F).sup (blockSpan F) ∧
      IsCoverable F (A_I ∪ closure F) := by
  classical
  obtain ⟨A_I, hA_I_sub, j_I, hA_I_ind, hA_I_span⟩ := isSafe_compl_closure F
  let E := Module.Dual (ZMod 2) (Submodule.span (ZMod 2) F)
  let I := Finset.univ \ closure F
  let W_I : Submodule (ZMod 2) E := I.sup (blockSpan F)
  let q := W_I.mkQ
  have hS_cov_mod : IsSubspaceCoverable (closure F) (fun s => (blockSpan F s).map q) := by
    rw [isSubspaceCoverable_iff_rado]
    by_contra hnot
    push Not at hnot
    let bad := (closure F).powerset.filter fun (T : Finset V) =>
      Module.finrank (ZMod 2) ↥(T.sup (fun s => (blockSpan F s).map q)) < T.card
    have hbad_ne : bad.Nonempty := by
      obtain ⟨T, hTS, hTlt⟩ := hnot
      exact ⟨T, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hTS, hTlt⟩⟩
    obtain ⟨T, hT_mem, hT_min⟩ := bad.exists_min_image Finset.card hbad_ne
    have hTS : T ⊆ closure F := Finset.mem_powerset.1 (Finset.mem_filter.1 hT_mem).1
    have hTlt : Module.finrank (ZMod 2) ↥(T.sup (fun s => (blockSpan F s).map q)) < T.card :=
      (Finset.mem_filter.1 hT_mem).2
    have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨x, hxT⟩ := hTne
    let T' := T.erase x
    have hrT' : ∀ U ⊆ T', U.card ≤ Module.finrank (ZMod 2)
        ↥(U.sup (fun s => (blockSpan F s).map q)) := by
      intro U hUT'
      by_contra hUlt
      have hU_bad : U ∈ bad := Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (hUT'.trans ((Finset.erase_subset _ _).trans hTS)), by omega⟩
      have hU_lt_T : U.card < T.card := (Finset.card_le_card hUT').trans_lt
        (Finset.card_erase_lt_of_mem hxT)
      have := hT_min U hU_bad
      omega
    have hT'_sub : IsSubspaceCoverable T' (fun s => (blockSpan F s).map q) :=
      isSubspaceCoverable_iff_rado.2 hrT'
    obtain ⟨w, hw_mem, hw_ind⟩ := hT'_sub
    have hw_gen : ∀ t : T', w t ∈ Submodule.span (ZMod 2)
        (Set.range fun j : Fin ℓ => q (colVec F (t.1, j))) := fun t => by
      have hm := hw_mem t
      dsimp only at hm
      rw [blockSpan_eq_span] at hm
      rw [Submodule.map_span, ← Set.range_comp] at hm
      exact hm
    obtain ⟨w', hw'_col, _, hw'_ind⟩ := replace_subspace_with_generators hw_gen hw_ind Finset.univ
    choose j_T hj_T using fun t : T' => hw'_col t (Finset.mem_univ t)
    have hj_T_ind : LinearIndependent (ZMod 2) (fun t : T' => q (colVec F (t.1, j_T t))) := by
      have hfn : (fun t : T' => q (colVec F (t.1, j_T t))) = w' := funext fun t => (hj_T t).symm
      rwa [hfn]
    have hT_eq_T' : T.sup (fun s => (blockSpan F s).map q) =
        T'.sup (fun s => (blockSpan F s).map q) := by
      refine (Submodule.eq_of_le_of_finrank_eq
        (Finset.sup_mono (Finset.erase_subset _ _)) ?_).symm
      have h1 := hrT' T' Finset.Subset.rfl
      have h2 : Module.finrank (ZMod 2) ↥(T'.sup (fun s => (blockSpan F s).map q)) ≤
          Module.finrank (ZMod 2) ↥(T.sup (fun s => (blockSpan F s).map q)) :=
        Submodule.finrank_mono (Finset.sup_mono (Finset.erase_subset _ _))
      have hcardT : T.card = T'.card + 1 := (Finset.card_erase_add_one hxT).symm
      omega
    have hT'_span_mod : Submodule.span (ZMod 2)
        (Set.range fun t : T' => q (colVec F (t.1, j_T t))) =
        T.sup (fun s => (blockSpan F s).map q) := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨t, rfl⟩
        exact Finset.le_sup (f := fun s => (blockSpan F s).map q)
          (Finset.erase_subset _ _ t.2) ⟨colVec F (t.1, j_T t), colVec_mem_blockSpan F _ _, rfl⟩
      · have hr1 := hrT' T' Finset.Subset.rfl
        have hcardT : T.card = T'.card + 1 := (Finset.card_erase_add_one hxT).symm
        rw [finrank_span_eq_card hj_T_ind, Fintype.card_coe, hT_eq_T']
        rw [hT_eq_T'] at hTlt
        omega
    have hdisj_AT' : Disjoint A_I T' := Finset.disjoint_left.2 fun a haI haT =>
      (Finset.mem_sdiff.1 (hA_I_sub haI)).2 (hTS (Finset.erase_subset _ _ haT))
    let j_comb : ↑(A_I ∪ T') → Fin ℓ := fun a =>
      if h : a.1 ∈ A_I then j_I ⟨a.1, h⟩
      else j_T ⟨a.1, (Finset.mem_union.1 a.2).resolve_left h⟩
    have hsafe_IT : IsSafe F (I ∪ T) := by
      refine ⟨A_I ∪ T', Finset.union_subset (hA_I_sub.trans Finset.subset_union_left)
          ((Finset.erase_subset _ _).trans Finset.subset_union_right), j_comb, ?_, ?_⟩
      · rw [linearIndependent_iff']
        intro s g hrel a ha
        let s₁ := s.filter fun b => b.1 ∈ A_I
        let s₂ := s.filter fun b => b.1 ∉ A_I
        have hs₁_in : (∑ b ∈ s₁, g b • colVec F (b.1, j_comb b)) ∈ W_I := by
          refine Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ ?_
          exact Finset.le_sup (f := blockSpan F) (hA_I_sub (Finset.mem_filter.1 hb).2)
            (colVec_mem_blockSpan F _ _)
        have hq_rel : ∑ b ∈ s₂, g b • q (colVec F (b.1, j_comb b)) = 0 := by
          have hsp := (Finset.sum_filter_add_sum_filter_not s (fun b => b.1 ∈ A_I)
            (fun b => g b • colVec F (b.1, j_comb b))).symm
          rw [hsp] at hrel
          have hq := congrArg q hrel
          rw [map_zero, map_add, Submodule.mkQ_apply,
            (Submodule.Quotient.mk_eq_zero W_I).2 hs₁_in, zero_add, map_sum] at hq
          simpa only [map_smul] using hq
        let map₂ : {b // b ∈ s₂} → T' := fun b =>
          ⟨b.1.1, (Finset.mem_union.1 b.1.2).resolve_left (Finset.mem_filter.1 b.2).2⟩
        have hmap₂_inj : Function.Injective map₂ := fun b₁ b₂ h =>
          Subtype.ext (Subtype.ext (congrArg (Subtype.val : T' → V) h))
        have hind_s₂ : LinearIndependent (ZMod 2)
            (fun b : {b // b ∈ s₂} => q (colVec F ((map₂ b).1, j_T (map₂ b)))) :=
          hj_T_ind.comp map₂ hmap₂_inj
        have hq_sub : ∑ b ∈ s₂.attach, g b.1 • q (colVec F ((map₂ b).1, j_T (map₂ b))) = 0 := by
          rw [← hq_rel, ← Finset.sum_attach s₂ (fun b => g b • q (colVec F (b.1, j_comb b)))]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hnb : b.1.1 ∉ A_I := (Finset.mem_filter.1 b.2).2
          simp [j_comb, hnb, map₂]
        have hs₂_zero : ∀ b ∈ s₂, g b = 0 := fun b hb =>
          (linearIndependent_iff'.1 hind_s₂) Finset.univ (fun b' => g b'.1)
            (by simpa using hq_sub) ⟨b, hb⟩ (Finset.mem_univ _)
        let map₁ : {b // b ∈ s₁} → A_I := fun b => ⟨b.1.1, (Finset.mem_filter.1 b.2).2⟩
        have hmap₁_inj : Function.Injective map₁ := fun b₁ b₂ h =>
          Subtype.ext (Subtype.ext (congrArg (Subtype.val : A_I → V) h))
        have hind_s₁ : LinearIndependent (ZMod 2)
            (fun b : {b // b ∈ s₁} => colVec F ((map₁ b).1, j_I (map₁ b))) :=
          hA_I_ind.comp map₁ hmap₁_inj
        have hsum₁ : ∑ b ∈ s₁.attach, g b.1 • colVec F ((map₁ b).1, j_I (map₁ b)) = 0 := by
          have hsp := (Finset.sum_filter_add_sum_filter_not s (fun b => b.1 ∈ A_I)
            (fun b => g b • colVec F (b.1, j_comb b))).symm
          rw [hsp] at hrel
          have hs₂z : ∑ b ∈ s₂, g b • colVec F (b.1, j_comb b) = 0 :=
            Finset.sum_eq_zero fun b hb => by rw [hs₂_zero b hb, zero_smul]
          change (∑ b ∈ s₁, g b • colVec F (b.1, j_comb b)) +
            (∑ b ∈ s₂, g b • colVec F (b.1, j_comb b)) = 0 at hrel
          rw [hs₂z, add_zero] at hrel
          rw [← hrel, ← Finset.sum_attach s₁ (fun b => g b • colVec F (b.1, j_comb b))]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp [j_comb, (Finset.mem_filter.1 b.2).2, map₁]
        by_cases ha₁ : a.1 ∈ A_I
        · exact (linearIndependent_iff'.1 hind_s₁) Finset.univ (fun b' => g b'.1)
            (by simpa using hsum₁) ⟨a, Finset.mem_filter.2 ⟨ha, ha₁⟩⟩ (Finset.mem_univ _)
        · exact hs₂_zero a (Finset.mem_filter.2 ⟨ha, ha₁⟩)
      · refine le_antisymm ?_ ?_
        · rw [Submodule.span_le]
          rintro _ ⟨a, rfl⟩
          have haU : a.1 ∈ I ∪ T := by
            rcases Finset.mem_union.1 a.2 with haI | haT
            · exact Finset.mem_union_left _ (hA_I_sub haI)
            · exact Finset.mem_union_right _ (Finset.erase_subset _ _ haT)
          exact Finset.le_sup (f := blockSpan F) haU (colVec_mem_blockSpan F _ _)
        · intro v hv
          have hqv : q v ∈ T.sup (fun s => (blockSpan F s).map q) := by
            have hW_map : ((I ∪ T).sup (blockSpan F)).map q =
                T.sup (fun s => (blockSpan F s).map q) := by
              rw [Finset.sup_union, Submodule.map_sup]
              have hW0 : W_I.map q = ⊥ := eq_bot_iff.2 (by
                rintro _ ⟨y, hy, rfl⟩
                exact (Submodule.Quotient.mk_eq_zero W_I).2 hy)
              have hT_map : ∀ S : Finset V, (S.sup (blockSpan F)).map q =
                  S.sup (fun s => (blockSpan F s).map q) := by
                intro S
                induction S using Finset.induction with
                | empty => simp
                | @insert z zs _ ihz => rw [Finset.sup_insert, Submodule.map_sup, ihz,
                    Finset.sup_insert]
              dsimp only [W_I] at hW0
              rw [hW0, bot_sup_eq, hT_map T]
            rw [← hW_map]
            exact Submodule.mem_map_of_mem hv
          rw [← hT'_span_mod, Finsupp.mem_span_iff_linearCombination] at hqv
          obtain ⟨c, hc⟩ := hqv
          have hpre : ∀ x : ↑(Set.range fun t : T' => q (colVec F (t.1, j_T t))),
              ∃ t : T', q (colVec F (t.1, j_T t)) = x.1 := fun x => x.2
          choose pre_t hpre_t using hpre
          let u : E := c.sum fun t r => r • colVec F ((pre_t t).1, j_T (pre_t t))
          have hu_mem : u ∈ Submodule.span (ZMod 2)
              (Set.range fun a : ↑(A_I ∪ T') => colVec F (a.1, j_comb a)) := by
            refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
            have hnt : (pre_t t).1 ∉ A_I := fun h =>
              Finset.disjoint_left.1 hdisj_AT' h (pre_t t).2
            refine Submodule.subset_span ⟨⟨(pre_t t).1, Finset.mem_union_right _ (pre_t t).2⟩, ?_⟩
            dsimp [j_comb]
            rw [dite_eq_right hnt]
          have hqu : q u = q v := by
            rw [← hc]
            dsimp [u, Finsupp.linearCombination_apply, Finsupp.sum]
            rw [map_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [map_smul, hpre_t t]
          have hvu_W : v - u ∈ W_I := by
            rw [← Submodule.Quotient.mk_eq_zero W_I, ← Submodule.mkQ_apply]
            change q (v - u) = 0
            rw [map_sub, hqu, sub_self]
          dsimp only [W_I, I] at hvu_W
          rw [← hA_I_span] at hvu_W
          have hvu_mem : v - u ∈ Submodule.span (ZMod 2)
              (Set.range fun a : ↑(A_I ∪ T') => colVec F (a.1, j_comb a)) := by
            refine Submodule.span_mono ?_ hvu_W
            rintro _ ⟨a, rfl⟩
            refine ⟨⟨a.1, Finset.mem_union_left _ a.2⟩, ?_⟩
            simp [j_comb, a.2]
          have heq : v = (v - u) + u := by abel
          rw [heq]
          exact Submodule.add_mem _ hvu_mem hu_mem
    have hcomp_eq : Finset.univ \ (closure F \ T) = I ∪ T := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, I]
      by_cases hyCl : y ∈ closure F
      · simp [hyCl]
      · simp [hyCl]
    rw [← hcomp_eq] at hsafe_IT
    have hx_mem : x ∈ closure F \ T :=
      (mem_closure_iff.1 (hTS hxT)) (closure F \ T) hsafe_IT
    exact (Finset.mem_sdiff.1 hx_mem).2 hxT
  obtain ⟨w, hw_mem, hw_ind⟩ := hS_cov_mod
  have hw_gen : ∀ s : closure F, w s ∈ Submodule.span (ZMod 2)
      (Set.range fun j : Fin ℓ => q (colVec F (s.1, j))) := fun s => by
    have hm := hw_mem s
    dsimp only at hm
    rw [blockSpan_eq_span] at hm
    rw [Submodule.map_span, ← Set.range_comp] at hm
    exact hm
  obtain ⟨w', hw'_col, _, hw'_ind⟩ := replace_subspace_with_generators hw_gen hw_ind Finset.univ
  choose j_S hj_S using fun s : closure F => hw'_col s (Finset.mem_univ s)
  have hj_S_ind : LinearIndependent (ZMod 2) (fun s : closure F => q (colVec F (s.1, j_S s))) := by
    have hfn : (fun s : closure F => q (colVec F (s.1, j_S s))) = w' :=
      funext fun s => (hj_S s).symm
    rwa [hfn]
  have hdisj_AS : Disjoint A_I (closure F) := Finset.disjoint_left.2 fun a haI haS =>
    (Finset.mem_sdiff.1 (hA_I_sub haI)).2 haS
  let j_comb : ↑(A_I ∪ closure F) → Fin ℓ := fun a =>
    if h : a.1 ∈ A_I then j_I ⟨a.1, h⟩
    else j_S ⟨a.1, (Finset.mem_union.1 a.2).resolve_left h⟩
  refine ⟨A_I, hA_I_sub, j_I, hA_I_ind, hA_I_span, j_comb, ?_⟩
  rw [linearIndependent_iff']
  intro s g hrel a ha
  let s₁ := s.filter fun b => b.1 ∈ A_I
  let s₂ := s.filter fun b => b.1 ∉ A_I
  have hs₁_in : (∑ b ∈ s₁, g b • colVec F (b.1, j_comb b)) ∈ W_I := by
    refine Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ ?_
    exact Finset.le_sup (f := blockSpan F) (hA_I_sub (Finset.mem_filter.1 hb).2)
      (colVec_mem_blockSpan F _ _)
  have hq_rel : ∑ b ∈ s₂, g b • q (colVec F (b.1, j_comb b)) = 0 := by
    have hsp := (Finset.sum_filter_add_sum_filter_not s (fun b => b.1 ∈ A_I)
      (fun b => g b • colVec F (b.1, j_comb b))).symm
    rw [hsp] at hrel
    have hq := congrArg q hrel
    rw [map_zero, map_add, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero W_I).2 hs₁_in, zero_add, map_sum] at hq
    simpa only [map_smul] using hq
  let map₂ : {b // b ∈ s₂} → closure F := fun b =>
    ⟨b.1.1, (Finset.mem_union.1 b.1.2).resolve_left (Finset.mem_filter.1 b.2).2⟩
  have hmap₂_inj : Function.Injective map₂ := fun b₁ b₂ h =>
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : closure F → V) h))
  have hind_s₂ : LinearIndependent (ZMod 2)
      (fun b : {b // b ∈ s₂} => q (colVec F ((map₂ b).1, j_S (map₂ b)))) :=
    hj_S_ind.comp map₂ hmap₂_inj
  have hq_sub : ∑ b ∈ s₂.attach, g b.1 • q (colVec F ((map₂ b).1, j_S (map₂ b))) = 0 := by
    rw [← hq_rel, ← Finset.sum_attach s₂ (fun b => g b • q (colVec F (b.1, j_comb b)))]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hnb : b.1.1 ∉ A_I := (Finset.mem_filter.1 b.2).2
    simp [j_comb, hnb, map₂]
  have hs₂_zero : ∀ b ∈ s₂, g b = 0 := fun b hb =>
    (linearIndependent_iff'.1 hind_s₂) Finset.univ (fun b' => g b'.1)
      (by simpa using hq_sub) ⟨b, hb⟩ (Finset.mem_univ _)
  let map₁ : {b // b ∈ s₁} → A_I := fun b => ⟨b.1.1, (Finset.mem_filter.1 b.2).2⟩
  have hmap₁_inj : Function.Injective map₁ := fun b₁ b₂ h =>
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : A_I → V) h))
  have hind_s₁ : LinearIndependent (ZMod 2)
      (fun b : {b // b ∈ s₁} => colVec F ((map₁ b).1, j_I (map₁ b))) :=
    hA_I_ind.comp map₁ hmap₁_inj
  have hsum₁ : ∑ b ∈ s₁.attach, g b.1 • colVec F ((map₁ b).1, j_I (map₁ b)) = 0 := by
    have hsp := (Finset.sum_filter_add_sum_filter_not s (fun b => b.1 ∈ A_I)
      (fun b => g b • colVec F (b.1, j_comb b))).symm
    rw [hsp] at hrel
    have hs₂z : ∑ b ∈ s₂, g b • colVec F (b.1, j_comb b) = 0 :=
      Finset.sum_eq_zero fun b hb => by rw [hs₂_zero b hb, zero_smul]
    change (∑ b ∈ s₁, g b • colVec F (b.1, j_comb b)) +
      (∑ b ∈ s₂, g b • colVec F (b.1, j_comb b)) = 0 at hrel
    rw [hs₂z, add_zero] at hrel
    rw [← hrel, ← Finset.sum_attach s₁ (fun b => g b • colVec F (b.1, j_comb b))]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [j_comb, (Finset.mem_filter.1 b.2).2, map₁]
  by_cases ha₁ : a.1 ∈ A_I
  · exact (linearIndependent_iff'.1 hind_s₁) Finset.univ (fun b' => g b'.1)
      (by simpa using hsum₁) ⟨a, Finset.mem_filter.2 ⟨ha, ha₁⟩⟩ (Finset.mem_univ _)
  · exact hs₂_zero a (Finset.mem_filter.2 ⟨ha, ha₁⟩)

/-- **Lemma 10**: `Cl(F) ⊆ tildeCl(F)`. -/
theorem lemma10_closure_subset_amortized [DecidableEq V] (F : Set (LinearForm (V × Fin ℓ))) :
    closure F ⊆ amortizedClosure F := by
  classical
  let S := closure F
  let B := amortizedClosure F
  let I := Finset.univ \ S
  let W_I := I.sup (blockSpan F)
  obtain ⟨A_I, hA_I_sub, j_I, hA_I_ind, hA_I_span, hcov_AS⟩ :=
    safe_basis_union_closure_isCoverable F
  intro x hxS
  by_contra hxB
  let U := B.filter (x < ·)
  have hcov_B : IsCoverable F B := amortizedClosure_isCoverable F
  have hcov_U : IsCoverable F U := hcov_B.mono (Finset.filter_subset _ _)
  have hnot_cov : ¬ IsCoverable F (insert x U) := by
    intro hcov
    have hlt : setWeight B < setWeight (insert x U) := by
      convert setWeight_insert_gt_of_lt hxB using 2
      ext z
      simp [U, B]
    have hle := setWeight_le_amortizedClosure hcov
    dsimp only [B] at hlt
    omega
  rw [isCoverable_iff_rado] at hnot_cov
  push Not at hnot_cov
  obtain ⟨T, hTU, hTlt⟩ := hnot_cov
  have hxT : x ∈ T := by
    by_contra hnx
    have hsub : T ⊆ U := fun y hy => by
      rcases Finset.mem_insert.1 (hTU hy) with rfl | hyU
      · exact absurd hy hnx
      · exact hyU
    have := hcov_U.rado T hsub
    omega
  let T' := T.erase x
  have hT'U : T' ⊆ U := fun y hy => by
    rcases Finset.mem_insert.1 (hTU (Finset.mem_erase.1 hy).2) with rfl | hyU
    · exact absurd rfl (Finset.mem_erase.1 hy).1
    · exact hyU
  have hT'B : T' ⊆ B := hT'U.trans (Finset.filter_subset _ _)
  have hcov_T' : IsCoverable F T' := hcov_B.mono hT'B
  have hrT' := hcov_T'.rado T' Finset.Subset.rfl
  have hcardT : T.card = T'.card + 1 := (Finset.card_erase_add_one hxT).symm
  have hT_fin_le : Module.finrank (ZMod 2) ↥(T'.sup (blockSpan F)) ≤
      Module.finrank (ZMod 2) ↥(T.sup (blockSpan F)) :=
    Submodule.finrank_mono (Finset.sup_mono (Finset.erase_subset _ _))
  have hT_sup_eq : T.sup (blockSpan F) = T'.sup (blockSpan F) :=
    (Submodule.eq_of_le_of_finrank_eq (Finset.sup_mono (Finset.erase_subset _ _)) (by omega)).symm
  have hT'_fin : Module.finrank (ZMod 2) ↥(T'.sup (blockSpan F)) = T'.card := by omega
  have hMx_le : blockSpan F x ≤ T'.sup (blockSpan F) := by
    rw [← hT_sup_eq]
    exact Finset.le_sup (f := blockSpan F) hxT
  let T_S := T' ∩ S
  let T_I := T' \ S
  have hA_I_card : A_I.card = Module.finrank (ZMod 2) W_I :=
    calc A_I.card = Fintype.card A_I := (Fintype.card_coe _).symm
      _ = Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2)
            (Set.range fun a : A_I => colVec F (a.1, j_I a))) :=
          (finrank_span_eq_card hA_I_ind).symm
      _ = Module.finrank (ZMod 2) W_I :=
          congrArg (fun M : Submodule (ZMod 2) _ => Module.finrank (ZMod 2) ↥M) hA_I_span
  have hT_I_sub : T_I ⊆ I := fun y hy =>
    Finset.mem_sdiff.2 ⟨Finset.mem_univ _, (Finset.mem_sdiff.1 hy).2⟩
  have hcov_TI : IsCoverable F T_I := hcov_T'.mono Finset.sdiff_subset
  have hTI_le : T_I.sup (blockSpan F) ≤ W_I ⊓ T'.sup (blockSpan F) :=
    le_inf (Finset.sup_mono hT_I_sub) (Finset.sup_mono Finset.sdiff_subset)
  have hTI_card_le : T_I.card ≤ Module.finrank (ZMod 2) ↥(W_I ⊓ T'.sup (blockSpan F)) :=
    (hcov_TI.rado T_I Finset.Subset.rfl).trans (Submodule.finrank_mono hTI_le)
  have hsubmod := Submodule.finrank_sup_add_finrank_inf_eq W_I (T'.sup (blockSpan F))
  have hsup_dim_le : Module.finrank (ZMod 2) ↥(W_I ⊔ T'.sup (blockSpan F)) ≤
      A_I.card + T_S.card := by
    have hTs_Ti : T'.card = T_S.card + T_I.card := (Finset.card_inter_add_card_sdiff T' S).symm
    omega
  let LHS := insert x (A_I ∪ T_S)
  have hLHS_sub : LHS ⊆ A_I ∪ S := by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact Finset.mem_union_right _ hxS
    · rcases Finset.mem_union.1 hy with hy | hy
      · exact Finset.mem_union_left _ hy
      · exact Finset.mem_union_right _ (Finset.mem_inter.1 hy).2
  have hcov_LHS : IsCoverable F LHS := hcov_AS.mono hLHS_sub
  have hLHS_sup_le : LHS.sup (blockSpan F) ≤ W_I ⊔ T'.sup (blockSpan F) := by
    rw [Finset.sup_le_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hMx_le.trans le_sup_right
    · rcases Finset.mem_union.1 hy with hy | hy
      · exact (Finset.le_sup (f := blockSpan F) (hA_I_sub hy)).trans le_sup_left
      · exact (Finset.le_sup (f := blockSpan F) (Finset.mem_inter.1 hy).1).trans le_sup_right
  have hLHS_card_le : LHS.card ≤ A_I.card + T_S.card :=
    (hcov_LHS.rado LHS Finset.Subset.rfl).trans
      ((Submodule.finrank_mono hLHS_sup_le).trans hsup_dim_le)
  have hx_not : x ∉ A_I ∪ T_S := by
    intro h
    rcases Finset.mem_union.1 h with hA | hT
    · exact (Finset.mem_sdiff.1 (hA_I_sub hA)).2 hxS
    · exact hxB (hT'B (Finset.mem_inter.1 hT).1)
  have hdisj_AT : Disjoint A_I T_S := Finset.disjoint_left.2 fun y hyA hyT =>
    (Finset.mem_sdiff.1 (hA_I_sub hyA)).2 (Finset.mem_inter.1 hyT).2
  have hLHS_card : LHS.card = A_I.card + T_S.card + 1 := by
    rw [Finset.card_insert_of_notMem hx_not, Finset.card_union_of_disjoint hdisj_AT]
  omega

/-- **Lemma 8 (3)**: `|Cl(F)| ≤ dim⟨F⟩`. -/
theorem lemma8_closure_card_le [DecidableEq V] (F : Set (LinearForm (V × Fin ℓ))) :
    (closure F).card ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) F) :=
  (Finset.card_le_card (lemma10_closure_subset_amortized F)).trans
    (lemma9_amortizedClosure_card_le F)

private theorem greedy_prefix_optimality_aux (F : Set (LinearForm (V × Fin ℓ))) (k : ℕ) :
    ∀ (v : V), (Finset.univ.filter (v < ·)).card = k →
      (∀ A : Finset V, IsCoverable F A → (∀ a ∈ A, v < a) →
        A.card ≤ ((amortizedClosure F).filter (v < ·)).card) ∧
      (∀ A : Finset V, IsCoverable F A → (∀ a ∈ A, v ≤ a) →
        A.card ≤ ((amortizedClosure F).filter (v ≤ ·)).card) := by
  let B := amortizedClosure F
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro v hk
    have hgt : ∀ A : Finset V, IsCoverable F A → (∀ a ∈ A, v < a) →
        A.card ≤ (B.filter (v < ·)).card := by
      intro A hA hAgt
      by_cases hAne : A.Nonempty
      · let w₀ := A.min' hAne
        have hw₀A : w₀ ∈ A := A.min'_mem hAne
        have hw₀_gt : v < w₀ := hAgt w₀ hw₀A
        have hk_lt : (Finset.univ.filter (w₀ < ·)).card < k := by
          rw [← hk]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
          · intro z hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            exact hw₀_gt.trans hz
          · intro heq
            have hw₀_in : w₀ ∈ Finset.univ.filter (v < ·) :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hw₀_gt⟩
            rw [← heq] at hw₀_in
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₀_in
            exact lt_irrefl w₀ hw₀_in
        have hIH := (ih _ hk_lt w₀ rfl).2 A hA fun a ha => A.min'_le a ha
        refine hIH.trans (Finset.card_le_card fun z hz => ?_)
        simp only [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, hw₀_gt.trans_le hz.2⟩
      · rw [Finset.not_nonempty_iff_eq_empty.1 hAne, Finset.card_empty]
        exact Nat.zero_le _
    refine ⟨hgt, fun A hA hAge => ?_⟩
    by_cases hvB : v ∈ B
    · have hA'_lt : ∀ a ∈ A.erase v, v < a := fun a ha =>
        lt_of_le_of_ne (hAge a (Finset.mem_erase.1 ha).2) (Ne.symm (Finset.mem_erase.1 ha).1)
      have h1 := hgt (A.erase v) (hA.mono (Finset.erase_subset _ _)) hA'_lt
      have hB_split : B.filter (v ≤ ·) = insert v (B.filter (v < ·)) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hzB, hvz⟩
          rcases eq_or_lt_of_le hvz with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hzB, hlt⟩
        · rintro (rfl | ⟨hzB, hlt⟩)
          · exact ⟨hvB, le_rfl⟩
          · exact ⟨hzB, hlt.le⟩
      have hv_nlt : v ∉ B.filter (v < ·) := fun h => lt_irrefl v (Finset.mem_filter.1 h).2
      rw [hB_split, Finset.card_insert_of_notMem hv_nlt]
      have hA_card : A.card ≤ (A.erase v).card + 1 := by
        by_cases hvA : v ∈ A
        · rw [Finset.card_erase_add_one hvA]
        · rw [Finset.erase_eq_of_notMem hvA]; omega
      omega
    · have hB_eq : B.filter (v ≤ ·) = B.filter (v < ·) := by
        ext z
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hzB, hvz⟩
          refine ⟨hzB, lt_of_le_of_ne hvz ?_⟩
          rintro rfl
          exact hvB hzB
        · rintro ⟨hzB, hvz⟩
          exact ⟨hzB, hvz.le⟩
      rw [hB_eq]
      by_contra hlt
      push Not at hlt
      let Bgt := B.filter (v < ·)
      have hcov_Bgt : IsCoverable F Bgt :=
        (amortizedClosure_isCoverable F).mono (Finset.filter_subset _ _)
      obtain ⟨x, hx, hcov_ins⟩ := hcov_Bgt.augment hA hlt
      have hxA : x ∈ A := (Finset.mem_sdiff.1 hx).1
      have hxnB : x ∉ Bgt := (Finset.mem_sdiff.1 hx).2
      rcases eq_or_lt_of_le (hAge x hxA) with rfl | hx_gt
      · have hwt := setWeight_insert_gt_of_lt hvB
        have hle := setWeight_le_amortizedClosure hcov_ins
        dsimp only [Bgt, B] at hwt hle
        omega
      · have hgt_ins : ∀ a ∈ insert x Bgt, v < a := fun a ha => by
          rcases Finset.mem_insert.1 ha with rfl | haB
          · exact hx_gt
          · exact (Finset.mem_filter.1 haB).2
        have h1 := hgt (insert x Bgt) hcov_ins hgt_ins
        rw [Finset.card_insert_of_notMem hxnB] at h1
        dsimp only [Bgt, B] at h1
        omega

private theorem greedy_prefix_optimality_gt {F : Set (LinearForm (V × Fin ℓ))} (v : V)
    {A : Finset V} (hA : IsCoverable F A) (hAgt : ∀ a ∈ A, v < a) :
    A.card ≤ ((amortizedClosure F).filter (v < ·)).card :=
  (greedy_prefix_optimality_aux F _ v rfl).1 A hA hAgt

private theorem greedy_prefix_optimality_ge {F : Set (LinearForm (V × Fin ℓ))} (v : V)
    {A : Finset V} (hA : IsCoverable F A) (hAge : ∀ a ∈ A, v ≤ a) :
    A.card ≤ ((amortizedClosure F).filter (v ≤ ·)).card :=
  (greedy_prefix_optimality_aux F _ v rfl).2 A hA hAge

theorem isCoverable_card_le_amortizedClosure {F : Set (LinearForm (V × Fin ℓ))}
    {A : Finset V} (hA : IsCoverable F A) :
    A.card ≤ (amortizedClosure F).card := by
  by_cases hAne : A.Nonempty
  · let v₀ := A.min' hAne
    have hge := greedy_prefix_optimality_ge v₀ hA fun a ha => A.min'_le a ha
    exact hge.trans (Finset.card_le_card (Finset.filter_subset _ _))
  · rw [Finset.not_nonempty_iff_eq_empty.1 hAne, Finset.card_empty]
    exact Nat.zero_le _

omit [Fintype V] [LinearOrder V] in
private theorem kernel_dualRestrict_insert_le_one [Finite V] (F : Set (LinearForm (V × Fin ℓ)))
    (f : LinearForm (V × Fin ℓ)) :
    Module.finrank (ZMod 2) ↥(LinearMap.ker (dualRestrict
      (Submodule.span_mono (Set.subset_insert f F)))) ≤ 1 := by
  let hsub : Submodule.span (ZMod 2) F ≤ Submodule.span (ZMod 2) (insert f F) :=
    Submodule.span_mono (Set.subset_insert f F)
  let π := dualRestrict hsub
  have hsurj : Function.Surjective π := dualRestrict_surjective hsub
  have hrng : LinearMap.range π = ⊤ := LinearMap.range_eq_top.2 hsurj
  have hrk := LinearMap.finrank_range_add_finrank_ker π
  rw [hrng, finrank_top, Subspace.dual_finrank_eq, Subspace.dual_finrank_eq] at hrk
  have hspan_eq : Submodule.span (ZMod 2) (insert f F) =
      Submodule.span (ZMod 2) {f} ⊔ Submodule.span (ZMod 2) F := by
    rw [← Submodule.span_union, Set.singleton_union]
  have hdim_le : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (insert f F)) ≤
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) F) + 1 := by
    rw [hspan_eq]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span (ZMod 2) {f}) (Submodule.span (ZMod 2) F)
    have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({f} : Set _)) ≤ 1 :=
      (finrank_span_le_card _).trans (by simp)
    omega
  dsimp only [π] at hrk
  omega

/-- **Lemma 11 (1)**: adding a linear form can only enlarge the amortized closure. -/
theorem lemma11_amortizedClosure_subset (F : Set (LinearForm (V × Fin ℓ)))
    (f : LinearForm (V × Fin ℓ)) :
    amortizedClosure F ⊆ amortizedClosure (insert f F) := by
  classical
  let F' := insert f F
  let B := amortizedClosure F
  let B' := amortizedClosure F'
  have hsub : Submodule.span (ZMod 2) F ≤ Submodule.span (ZMod 2) F' :=
    Submodule.span_mono (Set.subset_insert _ _)
  have hk : Module.finrank (ZMod 2) ↥(LinearMap.ker (dualRestrict hsub)) ≤ 1 :=
    kernel_dualRestrict_insert_le_one F f
  intro v hvB
  by_contra hvB'
  let Bgt := B.filter (v < ·)
  let B'gt := B'.filter (v < ·)
  let Bv := insert v Bgt
  have hBv_sub : Bv ⊆ B := fun y hy => by
    rcases Finset.mem_insert.1 hy with rfl | hy'
    · exact hvB
    · exact (Finset.mem_filter.1 hy').1
  have hcov_Bv : IsCoverable F Bv := (amortizedClosure_isCoverable F).mono hBv_sub
  have hv_nBgt : v ∉ Bgt := fun h => lt_irrefl v (Finset.mem_filter.1 h).2
  have hcov_B'gt : IsCoverable F' B'gt :=
    (amortizedClosure_isCoverable F').mono (Finset.filter_subset _ _)
  have hBv_card : Bv.card = Bgt.card + 1 := Finset.card_insert_of_notMem hv_nBgt
  have hnot_cov_ins : ¬ IsCoverable F' (insert v B'gt) := by
    intro hcov_ins
    have hcov_Bv' : IsCoverable F' Bv := hcov_Bv.of_span_le hsub
    have hB'gt_ge : (insert v B'gt).card ≤ (B'.filter (v ≤ ·)).card := by
      refine greedy_prefix_optimality_ge v hcov_ins fun a ha => ?_
      rcases Finset.mem_insert.1 ha with rfl | ha'
      · exact le_rfl
      · exact (Finset.mem_filter.1 ha').2.le
    have hB'_eq : B'.filter (v ≤ ·) = B'gt := by
      ext z
      simp only [Finset.mem_filter, B'gt]
      exact ⟨fun ⟨hz, hle⟩ => ⟨hz, lt_of_le_of_ne hle (by rintro rfl; exact hvB' hz)⟩,
        fun ⟨hz, hlt⟩ => ⟨hz, hlt.le⟩⟩
    have hv_nB'gt : v ∉ B'gt := fun h => lt_irrefl v (Finset.mem_filter.1 h).2
    rw [hB'_eq, Finset.card_insert_of_notMem hv_nB'gt] at hB'gt_ge
    omega
  rw [isCoverable_iff_rado] at hnot_cov_ins
  push Not at hnot_cov_ins
  obtain ⟨T, hTB', hTlt⟩ := hnot_cov_ins
  have hvT : v ∈ T := by
    by_contra hnv
    have hsubT : T ⊆ B'gt := fun y hy => by
      rcases Finset.mem_insert.1 (hTB' hy) with rfl | hy'
      · exact absurd hy hnv
      · exact hy'
    have := hcov_B'gt.rado T hsubT
    omega
  let T' := T.erase v
  have hT'B' : T' ⊆ B'gt := fun y hy => by
    rcases Finset.mem_insert.1 (hTB' (Finset.mem_erase.1 hy).2) with rfl | hy'
    · exact absurd rfl (Finset.mem_erase.1 hy).1
    · exact hy'
  have hcov_T' : IsCoverable F' T' := hcov_B'gt.mono hT'B'
  have hrT' := hcov_T'.rado T' Finset.Subset.rfl
  have hcardT : T.card = T'.card + 1 := (Finset.card_erase_add_one hvT).symm
  have hT_fin_le : Module.finrank (ZMod 2) ↥(T'.sup (blockSpan F')) ≤
      Module.finrank (ZMod 2) ↥(T.sup (blockSpan F')) :=
    Submodule.finrank_mono (Finset.sup_mono (Finset.erase_subset _ _))
  have hT_sup_eq : T.sup (blockSpan F') = T'.sup (blockSpan F') :=
    (Submodule.eq_of_le_of_finrank_eq (Finset.sup_mono (Finset.erase_subset _ _)) (by omega)).symm
  have hT'_dim : Module.finrank (ZMod 2) ↥(T'.sup (blockSpan F')) = T'.card := by omega
  have hMv_le' : blockSpan F' v ≤ T'.sup (blockSpan F') := by
    rw [← hT_sup_eq]
    exact Finset.le_sup (f := blockSpan F') hvT
  have hMv_le : blockSpan F v ≤ T'.sup (blockSpan F) := by
    rw [← map_dualRestrict_blockSpan hsub, ← map_dualRestrict_sup_blockSpan hsub]
    exact Submodule.map_mono hMv_le'
  have hT_extract : ∃ T₀ ⊆ T', IsCoverable F T₀ ∧
      Module.finrank (ZMod 2) ↥(T'.sup (blockSpan F)) ≤ T₀.card := by
    let π := dualRestrict hsub
    have hmap_T' : (T'.sup (blockSpan F')).map π = T'.sup (blockSpan F) :=
      map_dualRestrict_sup_blockSpan hsub T'
    have hdim_T' : Module.finrank (ZMod 2) ↥(T'.sup (blockSpan F)) ≤
        Module.finrank (ZMod 2) ↥(T'.sup (blockSpan F')) := by
      rw [← hmap_T']
      exact Submodule.finrank_map_le π _
    by_cases hT'cov : IsCoverable F T'
    · exact ⟨T', Finset.Subset.rfl, hT'cov, hdim_T'.trans hT'_dim.le⟩
    · obtain ⟨T₀, hT₀T', hcov_T₀, hcard_T₀⟩ := isCoverable_extract_of_span_le hsub hk hcov_T'
      have hT'_ncov := hT'cov
      rw [isCoverable_iff_rado] at hT'_ncov
      push Not at hT'_ncov
      obtain ⟨U, hUT', hUlt⟩ := hT'_ncov
      have hU_cov' : IsCoverable F' U := hcov_T'.mono hUT'
      have hUr' := hU_cov'.rado U Finset.Subset.rfl
      let W_U := U.sup (blockSpan F')
      let W_T' := T'.sup (blockSpan F')
      have hWU_le : W_U ≤ W_T' := Finset.sup_mono hUT'
      have hsub_rng : ∀ S : Finset V,
          LinearMap.range (π.domRestrict (S.sup (blockSpan F'))) = S.sup (blockSpan F) := by
        intro S
        rw [← map_dualRestrict_sup_blockSpan hsub S]
        ext y
        simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Submodule.mem_map,
          Subtype.exists]
        exact ⟨fun ⟨x, hx, hxy⟩ => ⟨x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ => ⟨x, hx, hxy⟩⟩
      have hker_dim : ∀ S : Submodule (ZMod 2) (Module.Dual (ZMod 2) (Submodule.span (ZMod 2) F')),
          Module.finrank (ZMod 2) ↥(S ⊓ LinearMap.ker π) =
            Module.finrank (ZMod 2) ↥(LinearMap.ker (π.domRestrict S)) := by
        intro S
        have hkm : ((LinearMap.ker π).comap S.subtype).map S.subtype = S ⊓ LinearMap.ker π := by
          ext x
          simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
            Submodule.mem_inf]
          exact ⟨fun ⟨y, hyk, hyx⟩ => hyx ▸ ⟨y.2, hyk⟩,
            fun ⟨hxS, hxk⟩ => ⟨⟨x, hxS⟩, hxk, rfl⟩⟩
        rw [← hkm]
        exact Submodule.finrank_map_subtype_eq S _
      have hrk_U := LinearMap.finrank_range_add_finrank_ker (π.domRestrict W_U)
      rw [hsub_rng U, ← hker_dim W_U] at hrk_U
      have hker_U_pos : 0 < Module.finrank (ZMod 2) ↥(W_U ⊓ LinearMap.ker π) := by
        change U.card ≤ Module.finrank (ZMod 2) ↥W_U at hUr'
        omega
      have hker_T'_pos : 0 < Module.finrank (ZMod 2) ↥(W_T' ⊓ LinearMap.ker π) :=
        lt_of_lt_of_le hker_U_pos (Submodule.finrank_mono (inf_le_inf_right _ hWU_le))
      have hrk_T' := LinearMap.finrank_range_add_finrank_ker (π.domRestrict W_T')
      rw [hsub_rng T', ← hker_dim W_T'] at hrk_T'
      change Module.finrank (ZMod 2) ↥W_T' = T'.card at hT'_dim
      have hker_le : Module.finrank (ZMod 2) ↥(W_T' ⊓ LinearMap.ker π) ≤ 1 :=
        (Submodule.finrank_mono inf_le_right).trans hk
      refine ⟨T₀, hT₀T', hcov_T₀, by omega⟩
  obtain ⟨T₀, hT₀T', hcov_T₀, hT₀_dim⟩ := hT_extract
  have hT₀_gt : ∀ a ∈ T₀, v < a := fun a ha => (Finset.mem_filter.1 (hT'B' (hT₀T' ha))).2
  have hv_nT₀ : v ∉ T₀ := fun hv => lt_irrefl v (hT₀_gt v hv)
  have hT₀_le_Bv : T₀.card ≤ Bv.card := by
    have hopt := greedy_prefix_optimality_gt v hcov_T₀ hT₀_gt
    dsimp only [Bv, Bgt, B] at hBv_card ⊢
    omega
  obtain ⟨C, hT₀C, hC_sub, hC_cov, hC_card⟩ :=
    isCoverable_augment_to hcov_T₀ hcov_Bv Bv.card hT₀_le_Bv le_rfl
  by_cases hvC : v ∈ C
  · have hins_sub : insert v T₀ ⊆ C := Finset.insert_subset_iff.2 ⟨hvC, hT₀C⟩
    have hcov_ins : IsCoverable F (insert v T₀) := hC_cov.mono hins_sub
    have hr := hcov_ins.rado (insert v T₀) Finset.Subset.rfl
    have hsup_le : (insert v T₀).sup (blockSpan F) ≤ T'.sup (blockSpan F) := by
      rw [Finset.sup_insert]
      exact sup_le hMv_le (Finset.sup_mono hT₀T')
    have hdim := Submodule.finrank_mono hsup_le
    rw [Finset.card_insert_of_notMem hv_nT₀] at hr
    omega
  · have hC_gt : ∀ a ∈ C, v < a := fun a ha => by
      rcases Finset.mem_union.1 (hC_sub ha) with haT₀ | haBv
      · exact hT₀_gt a haT₀
      · rcases Finset.mem_insert.1 haBv with rfl | haBgt
        · exact absurd ha hvC
        · exact (Finset.mem_filter.1 haBgt).2
    have h1 := greedy_prefix_optimality_gt v hC_cov hC_gt
    dsimp only [Bv, Bgt, B] at hBv_card hC_card
    omega

/-- **Lemma 11 (2)**: adding one linear form increases `|tildeCl|` by at most `1`. -/
theorem lemma11_amortizedClosure_card_le (F : Set (LinearForm (V × Fin ℓ)))
    (f : LinearForm (V × Fin ℓ)) :
    (amortizedClosure (insert f F)).card ≤ (amortizedClosure F).card + 1 := by
  have hsub : Submodule.span (ZMod 2) F ≤ Submodule.span (ZMod 2) (insert f F) :=
    Submodule.span_mono (Set.subset_insert _ _)
  have hk := kernel_dualRestrict_insert_le_one F f
  obtain ⟨A₀, _, hcov_A₀, hcard_le⟩ :=
    isCoverable_extract_of_span_le hsub hk (amortizedClosure_isCoverable (insert f F))
  have hle := isCoverable_card_le_amortizedClosure hcov_A₀
  omega

/-- Adding a list `fs` of linear forms enlarges `tildeCl` and increases its size by at most
`fs.length`. -/
theorem lemma11_amortizedClosure_list_card_le (F : Set (LinearForm (V × Fin ℓ)))
    (fs : List (LinearForm (V × Fin ℓ))) :
    amortizedClosure F ⊆ amortizedClosure (F ∪ {f | f ∈ fs}) ∧
    (amortizedClosure (F ∪ {f | f ∈ fs})).card ≤ (amortizedClosure F).card + fs.length := by
  induction fs with
  | nil =>
    have heq : F ∪ {f | f ∈ ([] : List (LinearForm (V × Fin ℓ)))} = F := by simp
    rw [heq]
    exact ⟨Finset.Subset.rfl, by omega⟩
  | cons f fs ih =>
    have heq : F ∪ {g | g ∈ f :: fs} = insert f (F ∪ {g | g ∈ fs}) := by
      ext g
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff]
      tauto
    rw [heq]
    have hsub := lemma11_amortizedClosure_subset (F ∪ {g | g ∈ fs}) f
    have hcard := lemma11_amortizedClosure_card_le (F ∪ {g | g ∈ fs}) f
    rw [List.length_cons]
    exact ⟨ih.1.trans hsub, by omega⟩

end WithLinearOrder

end AmortizedClosure

end Papers.lipics_itcs_2026_81
