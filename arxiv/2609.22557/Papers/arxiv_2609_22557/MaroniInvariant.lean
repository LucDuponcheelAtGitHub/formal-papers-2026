module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cesar Hilario, Rodrigo Salomão, Renato Vidal
   Martins, "Maximal singular curves over finite fields from elliptic and hyperelliptic curves",
   arXiv:2609.22557 (v3), https://arxiv.org/abs/2609.22557. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.FieldTheory.FunctionField.Place.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring

/-!
# Canonical-Pencil Filtration and Maroni Invariant

This module defines the Rosa–Stöhr canonical-pencil filtration `M_j = {z ∈ V | ∀ i ≤ j, x^i z ∈ V}`
and the intrinsic Maroni invariant of a canonical trigonal Gorenstein curve with canonical space
`V = H⁰(ω_C) ⊂ K(C)` and `g¹_3` pencil generator `x ∈ K(C)`, and proves that any canonical cone
basis `(1, x, …, x^{g-1}, Y)` with `v_P(x) = -2`, `v_P(Y) = -(2g - 3)`, and `-(2g - 2) ≤ v_P` on
`V` has Maroni invariant `0` (used in Theorem 3.5(d)).
-/

public section

noncomputable section

open TauCeti

namespace Papers.arxiv_2609_22557

universe u v

/-- The `j`-th Rosa–Stöhr canonical-pencil subspace `M_j = {z ∈ V | ∀ i ≤ j, x^i z ∈ V}`,
representing `H⁰(ω_C(-j D₁))` for a canonical space `V ⊂ F` and pencil generator `x ∈ F`. -/
def canonicalPencilSpace (k : Type u) {F : Type v} [Field k] [Field F] [Algebra k F]
    (V : Submodule k F) (x : F) (j : ℕ) : Submodule k F where
  carrier := {z : F | ∀ i ≤ j, x ^ i * z ∈ V}
  zero_mem' := fun _ _ ↦ by rw [mul_zero]; exact V.zero_mem
  add_mem' := fun ha hb i hi ↦ by rw [mul_add]; exact V.add_mem (ha i hi) (hb i hi)
  smul_mem' := fun c _ hz i hi ↦ by rw [mul_smul_comm]; exact V.smul_mem c (hz i hi)

/-- The **Maroni invariant** of a canonical trigonal Gorenstein curve with canonical space
`V = H⁰(ω_C) ⊂ F` and `g¹_3` pencil generator `x ∈ F`: the number of steps `j ≥ 1` where
`dim_k M_j - dim_k M_{j+1} = 2` (equivalently `n₂` in the scroll splitting `S_{n₁, n₂}` with
`n₁ ≥ n₂ ≥ 0` and `n₁ + n₂ = π - 2`; equals `0` precisely on a cone `S_{π-2, 0}`). -/
def maroniInvariant (k : Type u) {F : Type v} [Field k] [Field F] [Algebra k F]
    (V : Submodule k F) (x : F) : ℕ :=
  Nat.card {j : ℕ | 1 ≤ j ∧
    Module.finrank k (canonicalPencilSpace k V x j) -
      Module.finrank k (canonicalPencilSpace k V x (j + 1)) = 2}

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

@[simp]
theorem mem_canonicalPencilSpace_iff (V : Submodule k F) (x : F) (j : ℕ) (z : F) :
    z ∈ canonicalPencilSpace k V x j ↔ ∀ i ≤ j, x ^ i * z ∈ V := Iff.rfl

@[simp]
theorem canonicalPencilSpace_zero (V : Submodule k F) (x : F) :
    canonicalPencilSpace k V x 0 = V := by
  ext z; simp

theorem maroniInvariant_def (V : Submodule k F) (x : F) :
    maroniInvariant k V x =
      Nat.card {j : ℕ | 1 ≤ j ∧
        Module.finrank k (canonicalPencilSpace k V x j) -
          Module.finrank k (canonicalPencilSpace k V x (j + 1)) = 2} := by
  rfl

private theorem ord_sum_ge_of_forall_ge {ι : Type*} (P : Place k F) (t : Finset ι) (u : ι → F)
    (m : ℤ) (hu : ∀ i ∈ t, u i = 0 ∨ m ≤ P.ord (u i)) :
    ∑ i ∈ t, u i = 0 ∨ m ≤ P.ord (∑ i ∈ t, u i) := by
  classical
  induction t using Finset.induction_on with
  | empty => left; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha' := hu a (Finset.mem_insert_self a s)
    have hs' := ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    rcases ha' with ha0 | ham
    · rwa [ha0, zero_add]
    · rcases hs' with hs0 | hsm
      · rw [hs0, add_zero]; exact Or.inr ham
      · by_cases hsum : u a + ∑ i ∈ s, u i = 0
        · exact Or.inl hsum
        · exact Or.inr ((le_min ham hsm).trans (P.min_ord_le_ord_add hsum))

/-- Nonzero elements of a function field with pairwise distinct valuations at a place `P` are
linearly independent over the base field `k`. -/
theorem linearIndependent_of_ord_injective {ι : Type*} [Finite ι] (P : Place k F) (v : ι → F)
    (hv0 : ∀ i, v i ≠ 0) (hinj : Function.Injective (fun i ↦ P.ord (v i))) :
    LinearIndependent k v := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]; intro c hc i; by_contra hci
  let S : Finset ι := Finset.univ.filter (fun j ↦ c j ≠ 0)
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩⟩
  obtain ⟨i₀, hi₀S, hmin⟩ := Finset.exists_min_image S (fun j ↦ P.ord (v j)) hS
  have hterm : ∀ j ∈ S, P.ord (c j • v j) = P.ord (v j) := fun j hj ↦ by
    have hcj : c j ≠ 0 := (Finset.mem_filter.mp hj).2
    rw [Algebra.smul_def, P.ord_mul ((_root_.map_ne_zero _).mpr hcj) (hv0 j),
      P.ord_algebraMap, zero_add]
  have hsum_eq : ∑ j ∈ S, c j • v j = 0 := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_).trans hc
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    rw [hj, zero_smul]
  have hrest := ord_sum_ge_of_forall_ge P (S.erase i₀) (fun j ↦ c j • v j) (P.ord (v i₀) + 1)
    fun j hj ↦ by
      have hjS := Finset.mem_of_mem_erase hj
      have hlt : P.ord (v i₀) < P.ord (v j) :=
        lt_of_le_of_ne (hmin j hjS) fun h ↦ Finset.ne_of_mem_erase hj (hinj h.symm)
      exact Or.inr (by rw [hterm j hjS]; omega)
  have hi₀0 : c i₀ • v i₀ ≠ 0 := smul_ne_zero (Finset.mem_filter.mp hi₀S).2 (hv0 i₀)
  rw [← Finset.add_sum_erase S _ hi₀S] at hsum_eq
  rcases hrest with hr0 | hrm
  · rw [hr0, add_zero] at hsum_eq; exact hi₀0 hsum_eq
  · by_cases hr0 : ∑ j ∈ S.erase i₀, c j • v j = 0
    · rw [hr0, add_zero] at hsum_eq; exact hi₀0 hsum_eq
    · have h1 := congrArg P.ord (eq_neg_of_add_eq_zero_left hsum_eq)
      rw [Place.ord_neg, hterm i₀ hi₀S] at h1; omega

/-- For a canonical space `V = span_k(1, x, …, x^{g-1}, Y)` bounded at `P` by `-(2g - 2) ≤ v_P(z)`
with `v_P(x) = -2`, `v_P(Y) = -(2g - 3)`, and `2 ≤ g`, the Rosa–Stöhr canonical-pencil filtration
has `dim M_0 = g + 1`, `dim M_j = g - j` (`1 ≤ j ≤ g - 1`), and `dim M_j = 0` (`j ≥ g`), so the
Maroni invariant is `0`. -/
theorem canonicalPencilSpace_finrank_and_maroniInvariant_eq_zero
    (P : Place k F) {g : ℕ} (hg : 2 ≤ g) {x Y : F} {V : Submodule k F}
    (hx_ord : P.ord x = -2) (hY_ord : P.ord Y = -(2 * (g : ℤ) - 3))
    {s : Fin (g + 1) → F} (hs_cast : ∀ r : Fin g, s r.castSucc = x ^ r.1)
    (hs_last : s (Fin.last g) = Y) (hlin : LinearIndependent k s)
    (hspan : Submodule.span k (Set.range s) = V)
    (hordV : ∀ z ∈ V, z = 0 ∨ -(2 * (g : ℤ) - 2) ≤ P.ord z) :
    Module.finrank k (canonicalPencilSpace k V x 0) = g + 1 ∧
      (∀ j, 1 ≤ j → j ≤ g - 1 →
        Module.finrank k (canonicalPencilSpace k V x j) = g - j) ∧
      (∀ j, g ≤ j → Module.finrank k (canonicalPencilSpace k V x j) = 0) ∧
      maroniInvariant k V x = 0 := by
  classical
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, Place.ord_zero] at hx_ord; omega
  have hY0 : Y ≠ 0 := fun h ↦ by rw [h, Place.ord_zero] at hY_ord; omega
  have hM0 : Module.finrank k (canonicalPencilSpace k V x 0) = g + 1 := by
    rw [canonicalPencilSpace_zero, ← hspan, finrank_span_eq_card hlin, Fintype.card_fin]
  have hMj_eq : ∀ j, 1 ≤ j →
      canonicalPencilSpace k V x j =
        Submodule.span k (Set.range (fun r : Fin (g - j) ↦ x ^ r.1)) := fun j hj ↦ by
    apply le_antisymm
    · intro z hz
      have hzV : z ∈ Submodule.span k (Set.range s) :=
        hspan.symm ▸ by simpa only [pow_zero, one_mul] using hz 0 (Nat.zero_le j)
      obtain ⟨cf, hcf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hzV
      have hz_sum : z = ∑ i : Fin (g + 1), cf i • s i := by
        rw [← hcf, Finsupp.sum_fintype cf (fun i a ↦ a • s i) (fun _ ↦ zero_smul _ _)]
      rw [hz_sum] at hz ⊢
      let b : Fin (g + 1) → F := fun i ↦ x ^ j * s i
      have hb0 : ∀ i, b i ≠ 0 := fun i ↦ by
        refine Fin.lastCases ?_ (fun r ↦ ?_) i
        · dsimp only [b]; rw [hs_last]; exact mul_ne_zero (pow_ne_zero j hx0) hY0
        · dsimp only [b]; rw [hs_cast]; exact mul_ne_zero (pow_ne_zero j hx0) (pow_ne_zero r.1 hx0)
      have hbord : ∀ i, P.ord (b i) =
          if i = Fin.last g then -(2 * (j : ℤ) + 2 * (g : ℤ) - 3)
          else -2 * ((j : ℤ) + (i.1 : ℤ)) := fun i ↦ by
        refine Fin.lastCases ?_ (fun r ↦ ?_) i
        · simp only [b, hs_last, ↓reduceIte, P.ord_mul (pow_ne_zero j hx0) hY0,
            Place.ord_pow, hx_ord, hY_ord]; ring
        · simp only [b, hs_cast, Fin.castSucc_ne_last, ↓reduceIte,
            P.ord_mul (pow_ne_zero j hx0) (pow_ne_zero r.1 hx0),
            Place.ord_pow, hx_ord, Fin.val_castSucc]; ring
      have hbord_inj : Function.Injective (fun i ↦ P.ord (b i)) := fun i₁ i₂ h ↦ by
        dsimp only at h
        rw [hbord, hbord] at h
        split_ifs at h with h1 h2 h2
        · exact h1.trans h2.symm
        · omega
        · omega
        · exact Fin.ext (by omega)
      let S : Finset (Fin (g + 1)) :=
        Finset.univ.filter fun i ↦ cf i ≠ 0 ∧ (i = Fin.last g ∨ g - j ≤ i.1)
      have hS_empty : S = ∅ := by
        by_contra hne
        have hne' : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
        obtain ⟨i₀, hi₀S, hmin⟩ := Finset.exists_min_image S (fun i ↦ P.ord (b i)) hne'
        have htail_mem : ∑ i ∈ S, cf i • b i ∈ V := by
          have hxj : x ^ j * ∑ i, cf i • s i ∈ V := hz j le_rfl
          rw [Finset.mul_sum] at hxj
          have hlow : ∑ i ∈ Finset.univ \ S, cf i • b i ∈ V := Submodule.sum_mem _ fun i hi ↦ by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S, Finset.mem_filter,
              not_and_or, not_or, not_le] at hi
            rcases hi with hc0 | ⟨hlast, hlt⟩
            · rw [not_not.mp hc0, zero_smul]; exact V.zero_mem
            · have hi_lt : i.1 < g := by omega
              have hidx : i.1 + j < g := by omega
              have hsi : s i = x ^ i.1 := by
                have h1 := hs_cast ⟨i.1, hi_lt⟩
                rwa [show (⟨i.1, hi_lt⟩ : Fin g).castSucc = i from Fin.ext rfl] at h1
              have hsij : s (⟨i.1 + j, hidx⟩ : Fin g).castSucc = x ^ (i.1 + j) :=
                hs_cast ⟨i.1 + j, hidx⟩
              have hb_eq : b i = s (⟨i.1 + j, hidx⟩ : Fin g).castSucc := by
                dsimp only [b]; rw [hsi, hsij, ← pow_add, add_comm]
              rw [hb_eq]
              exact Submodule.smul_mem _ _ (hspan ▸ Submodule.subset_span ⟨_, rfl⟩)
          have hsplit : ∑ i ∈ S, cf i • b i =
              (∑ i : Fin (g + 1), cf i • b i) - ∑ i ∈ Finset.univ \ S, cf i • b i := by
            rw [eq_sub_iff_add_eq, add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
          rw [hsplit]
          exact V.sub_mem (by simpa only [b, mul_smul_comm] using hxj) hlow
        have hi₀_lt : P.ord (b i₀) < -(2 * (g : ℤ) - 2) := by
          have hcond := (Finset.mem_filter.mp hi₀S).2.2
          rw [hbord]; rcases hcond with hlast | hge
          · simp only [hlast, ↓reduceIte]; omega
          · split_ifs <;> omega
        have hterm_ord : ∀ i ∈ S, P.ord (cf i • b i) = P.ord (b i) := fun i hi ↦ by
          have hc0 : cf i ≠ 0 := (Finset.mem_filter.mp hi).2.1
          rw [Algebra.smul_def, P.ord_mul ((_root_.map_ne_zero _).mpr hc0) (hb0 i),
            P.ord_algebraMap, zero_add]
        have hrest := ord_sum_ge_of_forall_ge P (S.erase i₀) (fun i ↦ cf i • b i)
          (P.ord (b i₀) + 1) fun i hi ↦ by
            have hiS : i ∈ S := Finset.mem_of_mem_erase hi
            have hine : i ≠ i₀ := Finset.ne_of_mem_erase hi
            have hlt : P.ord (b i₀) < P.ord (b i) :=
              lt_of_le_of_ne (hmin i hiS) fun heq ↦ hine (hbord_inj heq.symm)
            exact Or.inr (by rw [hterm_ord i hiS]; omega)
        have hi₀_ne0 : cf i₀ • b i₀ ≠ 0 :=
          smul_ne_zero (Finset.mem_filter.mp hi₀S).2.1 (hb0 i₀)
        have hord_tail : P.ord (∑ i ∈ S, cf i • b i) = P.ord (b i₀) := by
          rw [← Finset.add_sum_erase S _ hi₀S]
          rcases hrest with hr0 | hrm
          · rw [hr0, add_zero, hterm_ord i₀ hi₀S]
          · by_cases hr0 : ∑ x ∈ S.erase i₀, cf x • b x = 0
            · rw [hr0, add_zero, hterm_ord i₀ hi₀S]
            · rw [P.ord_add_eq_min_of_ord_ne hi₀_ne0 hr0 (by rw [hterm_ord i₀ hi₀S]; omega),
                hterm_ord i₀ hi₀S, min_eq_left (by omega)]
        rcases hordV _ htail_mem with ht0 | htge
        · rw [ht0, Place.ord_zero] at hord_tail; omega
        · omega
      have hkill : ∀ i : Fin (g + 1), i = Fin.last g ∨ g - j ≤ i.1 → cf i = 0 := fun i hi ↦ by
        by_contra hc0
        exact Finset.notMem_empty i (hS_empty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc0, hi⟩)
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hcond : i = Fin.last g ∨ g - j ≤ i.1
      · rw [hkill i hcond, zero_smul]; exact Submodule.zero_mem _
      · push Not at hcond
        have hi_lt : i.1 < g := by omega
        have hsi : s i = x ^ i.1 := by
          have h1 := hs_cast ⟨i.1, hi_lt⟩
          rwa [show (⟨i.1, hi_lt⟩ : Fin g).castSucc = i from Fin.ext rfl] at h1
        rw [hsi]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.1, hcond.2⟩, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩ i hi
      have hidx : i + r.1 < g := by omega
      have hmem : x ^ (i + r.1) ∈ V := by
        rw [← hs_cast ⟨i + r.1, hidx⟩, ← hspan]
        exact Submodule.subset_span ⟨_, rfl⟩
      simpa only [pow_add] using hmem
  have hM_fin : ∀ j, 1 ≤ j →
      Module.finrank k (canonicalPencilSpace k V x j) = g - j := fun j hj ↦ by
    rw [hMj_eq j hj]
    have hlin' : LinearIndependent k (fun r : Fin (g - j) ↦ x ^ r.1) := by
      have hcomp := hlin.comp (fun r : Fin (g - j) ↦ (⟨r.1, by omega⟩ : Fin g).castSucc)
        fun r₁ r₂ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)
      simpa only [Function.comp_def, hs_cast] using hcomp
    rw [finrank_span_eq_card hlin', Fintype.card_fin]
  refine ⟨hM0, fun j hj1 _ ↦ hM_fin j hj1, fun j hjg ↦ by rw [hM_fin j (by omega)]; omega, ?_⟩
  rw [maroniInvariant_def]
  have hemp : {j : ℕ | 1 ≤ j ∧
      Module.finrank k (canonicalPencilSpace k V x j) -
        Module.finrank k (canonicalPencilSpace k V x (j + 1)) = 2} = ∅ := by
    ext j; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hj1
    rw [hM_fin j hj1, hM_fin (j + 1) (by omega)]; omega
  rw [hemp]; simp

attribute [nolint defsWithUnderscore] canonicalPencilSpace maroniInvariant
end Papers.arxiv_2609_22557
