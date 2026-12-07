module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lale Özkahya and Polat Sarıyerli,
"Star Coloring of Hypergraphs", arXiv:2607.06082 (v1), https://arxiv.org/abs/2607.06082v1.
Original paper copyright (c) 2026 Lale Özkahya and Polat Sarıyerli, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SetFamily.Sunflower
public import Papers.arxiv_2607_06082.Defs

/-!
# Stars, Sunflowers, Cycles, Star Colorings, and Acyclic Colorings

Definitions and basic structural equivalences for star hypergraphs, sunflower hypergraphs, cycles of
length $m$, star colorings, acyclic colorings, and their chromatic parameters from Section 2 of
Özkahya and Sarıyerli, *"Star Coloring of Hypergraphs"* (`arXiv:2607.06082v1`).

## Main declarations

- `Papers.arxiv_2607_06082.IsStar`, `Papers.arxiv_2607_06082.IsSunflower`,
  `Papers.arxiv_2607_06082.IsCycleOfLength`: star, sunflower, and cycle hypergraphs, plus
  `IsBalancedTriangle.isCycleOfLength_three`.
- `Papers.arxiv_2607_06082.IsStarColoring`, `Papers.arxiv_2607_06082.IsAcyclicColoring`,
  `Papers.arxiv_2607_06082.starChromaticNumber`,
  `Papers.arxiv_2607_06082.maxStarChromaticNumber`,
  `Papers.arxiv_2607_06082.acyclicChromaticNumber`,
  `Papers.arxiv_2607_06082.maxAcyclicChromaticNumber`: star and acyclic colorings and chromatic
  parameters, plus `IsStarColoring.isAcyclicColoring`.

## Source correspondence

- Section 2 (`submission_arxiv2026.tex:118-166`):
  `IsStar`, `IsSunflower`, `IsSunflower.isStar`, `IsCycleOfLength`, `IsStarColoring`,
  `IsAcyclicColoring`, `starChromaticNumber`, `maxStarChromaticNumber`, `acyclicChromaticNumber`,
  `maxAcyclicChromaticNumber`.

## Formalization Notes

In Section 2, the parenthetical defining acyclic colorings reads "only bicolored subhypergraphs are
allowed to be stars (cycles of length at least three, resp.)"; the intended meaning from Sections 1
and 2 (including $\chi_a^r(d) \le \chi_s^r(d)$) is a proper coloring with no bicolored cycles of
length at least three, formalized in `IsAcyclicColoring`.
-/

public section

namespace Papers.arxiv_2607_06082

open Hypergraph
open scoped Finset

section Helpers

variable {V C C' : Type*}

private lemma isProperColoring_of_isSubhypergraph {H₁ H₂ : Hypergraph V} {c : V → C}
    (hc : H₂.IsProperColoring c) (hsub : H₁.IsSubhypergraph H₂) : H₁.IsProperColoring c :=
  fun e he ↦ (isProperColoring_def H₂ c).mp hc e ((isSubhypergraph_iff.mp hsub).2 he)
private lemma isProperColoring_comp_of_injOn {H : Hypergraph V} {c : V → C} {f : C → C'}
    (hc : H.IsProperColoring c) (hf : Set.InjOn f (c '' V(H))) : H.IsProperColoring (f ∘ c) := by
  intro e he
  obtain ⟨u, hu, v, hv, huv⟩ := (isProperColoring_def H c).mp hc e he
  exact ⟨u, hu, v, hv, fun heq ↦ huv (hf ⟨u, H.mem_vertexSet_of_mem_edgeSet he hu, rfl⟩
    ⟨v, H.mem_vertexSet_of_mem_edgeSet he hv, rfl⟩ heq)⟩
private lemma exists_nat_lt_iff_fin {P : ∀ {C : Type}, (V → C) → Prop} {s : Set V} {k : ℕ}
    (hk : 1 ≤ k)
    (hcomp : ∀ {C C' : Type} {c : V → C} {f : C → C'}, P c → Set.InjOn f (c '' s) → P (f ∘ c)) :
    (∃ c : V → ℕ, (∀ v ∈ s, c v < k) ∧ P c) ↔ ∃ c : V → Fin k, P c := by
  refine ⟨fun ⟨c, hlt, hc⟩ ↦ ?_, fun ⟨c, hc⟩ ↦
    ⟨Fin.val ∘ c, fun v _ ↦ (c v).2, hcomp hc Fin.val_injective.injOn⟩⟩
  refine ⟨(fun n ↦ ⟨n % k, Nat.mod_lt n hk⟩) ∘ c, hcomp hc ?_⟩
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ heq
  have hmod : c u % k = c v % k := congrArg Fin.val heq
  rwa [Nat.mod_eq_of_lt (hlt u hu), Nat.mod_eq_of_lt (hlt v hv)] at hmod


end Helpers

section StarsSunflowersCycles

variable {V C C' : Type*}

/-- A hypergraph `H` is a *star* if it has at least `2` hyperedges, finitely many hyperedges,
`V(H) = ⋃₀ E(H)`, and a vertex common to all hyperedges. -/
def IsStar (H : Hypergraph V) : Prop :=
  2 ≤ H.size ∧ E(H).Finite ∧ V(H) = ⋃₀ E(H) ∧ (⋂ e ∈ E(H), e).Nonempty
lemma isStar_def (H : Hypergraph V) :
    IsStar H ↔ 2 ≤ H.size ∧ E(H).Finite ∧ V(H) = ⋃₀ E(H) ∧ (⋂ e ∈ E(H), e).Nonempty := Iff.rfl
@[grind =] theorem isStar_iff {H : Hypergraph V} :
    IsStar H ↔ 2 ≤ H.size ∧ E(H).Finite ∧ V(H) = ⋃₀ E(H) ∧ (⋂ e ∈ E(H), e).Nonempty := Iff.rfl

/-- A hypergraph `H` is a *sunflower* if it has at least `2` hyperedges, finitely many hyperedges,
`V(H) = ⋃₀ E(H)`, and a nonempty core `C` such that `E(H)` is a sunflower with core `C`. -/
def IsSunflower (H : Hypergraph V) : Prop :=
  2 ≤ H.size ∧ E(H).Finite ∧ V(H) = ⋃₀ E(H) ∧
    ∃ C : Set V, C.Nonempty ∧ PaperLib.Sunflower.IsSunflowerWithCore C E(H)
lemma isSunflower_def (H : Hypergraph V) :
    IsSunflower H ↔ 2 ≤ H.size ∧ E(H).Finite ∧ V(H) = ⋃₀ E(H) ∧
      ∃ C : Set V, C.Nonempty ∧ PaperLib.Sunflower.IsSunflowerWithCore C E(H) := Iff.rfl
@[grind =] theorem isSunflower_iff {H : Hypergraph V} :
    IsSunflower H ↔ 2 ≤ H.size ∧ E(H).Finite ∧ V(H) = ⋃₀ E(H) ∧
      ∃ C : Set V, C.Nonempty ∧ PaperLib.Sunflower.IsSunflowerWithCore C E(H) := Iff.rfl

/-- Every sunflower hypergraph (with nonempty core) is a star hypergraph. -/
theorem IsSunflower.isStar {H : Hypergraph V} (h : IsSunflower H) : IsStar H := by
  obtain ⟨hsize, hfin, hV, C, ⟨x, hxC⟩, hsun⟩ := h
  have hnt : E(H).Nontrivial := (Set.one_lt_ncard hfin).mp (by rw [← size_def]; omega)
  exact ⟨hsize, hfin, hV, ⟨x, Set.mem_iInter.mpr fun e ↦
    Set.mem_iInter.mpr fun he ↦ hsun.core_le_of_nontrivial hnt he hxC⟩⟩

/-- A hypergraph `H` is a *cycle of length `m`* (`1 ≤ m`) if its hyperedges can be cyclically
indexed injectively by `ZMod m` covering `V(H)` with consecutive pairs intersecting and consecutive
triples disjoint. -/
def IsCycleOfLength (H : Hypergraph V) (m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ E : ZMod m → Set V,
    Function.Injective E ∧ V(H) = (⋃ i, E i) ∧ E(H) = Set.range E ∧
    ∀ i : ZMod m, (E i ∩ E (i + 1)).Nonempty ∧ E (i - 1) ∩ E i ∩ E (i + 1) = ∅
lemma isCycleOfLength_def (H : Hypergraph V) (m : ℕ) :
    IsCycleOfLength H m ↔ 1 ≤ m ∧ ∃ E : ZMod m → Set V,
      Function.Injective E ∧ V(H) = (⋃ i, E i) ∧ E(H) = Set.range E ∧
      ∀ i : ZMod m, (E i ∩ E (i + 1)).Nonempty ∧ E (i - 1) ∩ E i ∩ E (i + 1) = ∅ := Iff.rfl
@[grind =] theorem isCycleOfLength_iff {H : Hypergraph V} {m : ℕ} :
    IsCycleOfLength H m ↔ 1 ≤ m ∧ ∃ E : ZMod m → Set V,
      Function.Injective E ∧ V(H) = (⋃ i, E i) ∧ E(H) = Set.range E ∧
      ∀ i : ZMod m, (E i ∩ E (i + 1)).Nonempty ∧ E (i - 1) ∩ E i ∩ E (i + 1) = ∅ := Iff.rfl

/-- A cycle of length `m` has `m` hyperedges. -/
theorem IsCycleOfLength.size_eq {H : Hypergraph V} {m : ℕ} (h : IsCycleOfLength H m) :
    H.size = m := by
  obtain ⟨hm, E, hinj, -, hE, -⟩ := h
  have : NeZero m := ⟨by omega⟩
  rw [size_def, hE, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, ZMod.card]

/-- Every cycle of length `m` is connected. -/
theorem IsCycleOfLength.isConnected {H : Hypergraph V} {m : ℕ} (h : IsCycleOfLength H m) :
    H.IsConnected := by
  obtain ⟨hm, E, -, hV, hE, hcond⟩ := h
  have : NeZero m := ⟨by omega⟩
  obtain ⟨x₀, hx₀, -⟩ := (hcond 0).1
  have hreach : ∀ (k : ℕ) (y : V), y ∈ E (k : ZMod m) → H.VertReachable x₀ y := by
    intro k; induction k with
    | zero => intro y hy; rw [Nat.cast_zero] at hy
              exact VertReachable.of_mem_edgeSet (hE ▸ Set.mem_range_self 0) hx₀ hy
    | succ k ih =>
      intro y hy; obtain ⟨z, hz₁, hz₂⟩ := (hcond (k : ZMod m)).1
      rw [Nat.cast_succ] at hy
      exact (ih z hz₁).trans (VertReachable.of_mem_edgeSet (hE ▸ Set.mem_range_self _) hz₂ hy)
  refine ⟨⟨x₀, hV ▸ Set.mem_iUnion.mpr ⟨0, hx₀⟩⟩, fun u hu v hv ↦ ?_⟩
  rw [hV] at hu hv
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
  rw [← ZMod.natCast_zmod_val i] at hi; rw [← ZMod.natCast_zmod_val j] at hj
  exact (hreach i.val u hi).symm.trans (hreach j.val v hj)

/-- No cycle of length `m` is a star hypergraph. -/
theorem IsCycleOfLength.not_isStar {H : Hypergraph V} {m : ℕ} (h : IsCycleOfLength H m) :
    ¬ IsStar H := by
  obtain ⟨-, E, -, -, hE, hcond⟩ := h
  rintro ⟨-, -, -, ⟨x, hx⟩⟩
  have hmem : ∀ i : ZMod m, x ∈ E i := fun i ↦
    (Set.mem_iInter₂.mp hx) (E i) (hE ▸ Set.mem_range_self i)
  have hcap : x ∈ E (0 - 1) ∩ E 0 ∩ E (0 + 1) := ⟨⟨hmem _, hmem _⟩, hmem _⟩
  rwa [(hcond 0).2] at hcap

/-- For `2 ≤ r`, every balanced triangle of uniformity `r` is a cycle of length `3`. -/
theorem IsBalancedTriangle.isCycleOfLength_three {H : Hypergraph V} {r : ℕ}
    (hH : IsBalancedTriangle H r) (hr : 2 ≤ r) : IsCycleOfLength H 3 := by
  obtain ⟨E₁, E₂, E₃, h₁₂, h₁₃, h₂₃, hf₁, hf₂, -, -, -, -, hV, hE, hcap,
    h₁₂c, h₁₃c, h₂₃c⟩ := isBalancedTriangle_iff.mp hH
  let E : ZMod 3 → Set V
    | ⟨0, _⟩ => E₁
    | ⟨1, _⟩ => E₂
    | ⟨2, _⟩ => E₃
  have hE0 : E 0 = E₁ := rfl
  have hE1 : E 1 = E₂ := rfl
  have hE2 : E 2 = E₃ := rfl
  have hne₁₂ : (E₁ ∩ E₂).Nonempty := (Set.ncard_pos (hf₁.inter_of_left E₂)).mp (by omega)
  have hne₁₃ : (E₁ ∩ E₃).Nonempty := (Set.ncard_pos (hf₁.inter_of_left E₃)).mp (by omega)
  have hne₂₃ : (E₂ ∩ E₃).Nonempty := (Set.ncard_pos (hf₂.inter_of_left E₃)).mp (by omega)
  refine ⟨by omega, E, ?_, ?_, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [E] <;> rfl
  · rw [hV]; ext x; simp only [Set.mem_union, Set.mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp only [E] at hi <;> tauto⟩
    rcases hx with (hx | hx) | hx <;> [exact ⟨0, hx⟩; exact ⟨1, hx⟩; exact ⟨2, hx⟩]
  · rw [hE]; ext f; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    refine ⟨?_, fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp only [E] at hi <;> tauto⟩
    rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
  · intro i; fin_cases i
    · change (E 0 ∩ E 1).Nonempty ∧ E 2 ∩ E 0 ∩ E 1 = ∅
      rw [hE0, hE1, hE2]
      exact ⟨hne₁₂, by simpa [Set.inter_comm, Set.inter_left_comm, Set.inter_assoc] using hcap⟩
    · change (E 1 ∩ E 2).Nonempty ∧ E 0 ∩ E 1 ∩ E 2 = ∅
      rw [hE0, hE1, hE2]; exact ⟨hne₂₃, hcap⟩
    · change (E 2 ∩ E 0).Nonempty ∧ E 1 ∩ E 2 ∩ E 0 = ∅
      rw [hE0, hE1, hE2]
      exact ⟨Set.inter_comm E₃ E₁ ▸ hne₁₃,
        by simpa [Set.inter_comm, Set.inter_left_comm, Set.inter_assoc] using hcap⟩

/-- A vertex coloring `c : V → C` is a *star coloring* of `H` if it is proper and every connected
bicolored subhypergraph of `H` with at least `2` hyperedges is a star. -/
def IsStarColoring (H : Hypergraph V) (c : V → C) : Prop :=
  H.IsProperColoring c ∧
    ∀ ⦃H' : Hypergraph V⦄, H'.IsSubhypergraph H → H'.IsConnected → 2 ≤ H'.size →
      IsBicolored H' c → IsStar H'
lemma isStarColoring_def (H : Hypergraph V) (c : V → C) :
    IsStarColoring H c ↔ H.IsProperColoring c ∧
      ∀ ⦃H' : Hypergraph V⦄, H'.IsSubhypergraph H → H'.IsConnected → 2 ≤ H'.size →
        IsBicolored H' c → IsStar H' := Iff.rfl
@[grind =] theorem isStarColoring_iff {H : Hypergraph V} {c : V → C} :
    IsStarColoring H c ↔ H.IsProperColoring c ∧
      ∀ ⦃H' : Hypergraph V⦄, H'.IsSubhypergraph H → H'.IsConnected → 2 ≤ H'.size →
        IsBicolored H' c → IsStar H' := Iff.rfl

/-- Post-composing a star coloring with a palette map injective on `c '' V(H)` yields a star
coloring. -/
theorem IsStarColoring.comp_of_injOn {H : Hypergraph V} {c : V → C} {f : C → C'}
    (hc : IsStarColoring H c) (hf : Set.InjOn f (c '' V(H))) : IsStarColoring H (f ∘ c) :=
  ⟨isProperColoring_comp_of_injOn hc.1 hf, fun _ hH' hconn hsize hbi ↦ hc.2 hH' hconn hsize
    ((isBicolored_comp_iff_of_injOn (hf.mono (Set.image_mono (isSubhypergraph_iff.mp hH').1))).mp
      hbi)⟩

/-- A vertex coloring `c : V → C` is an *acyclic coloring* of `H` if it is proper and no cycle
subhypergraph of `H` of length `m ≥ 3` is bicolored under `c`. -/
def IsAcyclicColoring (H : Hypergraph V) (c : V → C) : Prop :=
  H.IsProperColoring c ∧
    ∀ ⦃H' : Hypergraph V⦄ ⦃m : ℕ⦄, H'.IsSubhypergraph H → 3 ≤ m →
      IsCycleOfLength H' m → ¬ IsBicolored H' c
lemma isAcyclicColoring_def (H : Hypergraph V) (c : V → C) :
    IsAcyclicColoring H c ↔ H.IsProperColoring c ∧
      ∀ ⦃H' : Hypergraph V⦄ ⦃m : ℕ⦄, H'.IsSubhypergraph H → 3 ≤ m →
        IsCycleOfLength H' m → ¬ IsBicolored H' c := Iff.rfl
@[grind =] theorem isAcyclicColoring_iff {H : Hypergraph V} {c : V → C} :
    IsAcyclicColoring H c ↔ H.IsProperColoring c ∧
      ∀ ⦃H' : Hypergraph V⦄ ⦃m : ℕ⦄, H'.IsSubhypergraph H → 3 ≤ m →
        IsCycleOfLength H' m → ¬ IsBicolored H' c := Iff.rfl

/-- Post-composing an acyclic coloring with a palette map injective on `c '' V(H)` yields an
acyclic coloring. -/
theorem IsAcyclicColoring.comp_of_injOn {H : Hypergraph V} {c : V → C} {f : C → C'}
    (hc : IsAcyclicColoring H c) (hf : Set.InjOn f (c '' V(H))) : IsAcyclicColoring H (f ∘ c) :=
  ⟨isProperColoring_comp_of_injOn hc.1 hf, fun _ _ hH' hm hcyc hbi ↦ hc.2 hH' hm hcyc
    ((isBicolored_comp_iff_of_injOn (hf.mono (Set.image_mono (isSubhypergraph_iff.mp hH').1))).mp
      hbi)⟩

/-- Every star coloring of a hypergraph `H` is an acyclic coloring of `H`. -/
theorem IsStarColoring.isAcyclicColoring {H : Hypergraph V} {c : V → C}
    (hc : IsStarColoring H c) : IsAcyclicColoring H c :=
  ⟨hc.1, fun _ _ hH' hm hcyc hbi ↦
    hcyc.not_isStar (hc.2 hH' hcyc.isConnected (by rw [hcyc.size_eq]; omega) hbi)⟩

/-- A hypergraph `H` is *`k`-star-colorable* if it admits a star coloring into `{0, …, k - 1}` on
`V(H)`. -/
def IsKStarColorable (H : Hypergraph V) (k : ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ v ∈ V(H), c v < k) ∧ IsStarColoring H c
lemma isKStarColorable_def (H : Hypergraph V) (k : ℕ) :
    IsKStarColorable H k ↔ ∃ c : V → ℕ, (∀ v ∈ V(H), c v < k) ∧ IsStarColoring H c := Iff.rfl
@[grind =] theorem isKStarColorable_iff {H : Hypergraph V} {k : ℕ} :
    IsKStarColorable H k ↔ ∃ c : V → ℕ, (∀ v ∈ V(H), c v < k) ∧ IsStarColoring H c := Iff.rfl

/-- For `1 ≤ k`, `H` is `k`-star-colorable iff it admits a star coloring into `Fin k`. -/
theorem isKStarColorable_iff_fin {H : Hypergraph V} {k : ℕ} (hk : 1 ≤ k) :
    IsKStarColorable H k ↔ ∃ c : V → Fin k, IsStarColoring H c :=
  exists_nat_lt_iff_fin (P := fun c ↦ IsStarColoring H c) hk fun hc hf ↦ hc.comp_of_injOn hf

/-- The *star chromatic number* $\chi_s(H)$. -/
noncomputable def starChromaticNumber (H : Hypergraph V) : ℕ := sInf {k : ℕ | IsKStarColorable H k}
lemma starChromaticNumber_def (H : Hypergraph V) :
    starChromaticNumber H = sInf {k : ℕ | IsKStarColorable H k} := (rfl)

/-- If `H` is `k`-star-colorable, then `starChromaticNumber H ≤ k`. -/
theorem starChromaticNumber_le {H : Hypergraph V} {k : ℕ} (hk : IsKStarColorable H k) :
    starChromaticNumber H ≤ k := Nat.sInf_le hk

/-- If `H` is finitely star-colorable, then `H` is `starChromaticNumber H`-star-colorable. -/
theorem isKStarColorable_starChromaticNumber {H : Hypergraph V}
    (hne : ∃ k, IsKStarColorable H k) : IsKStarColorable H (starChromaticNumber H) :=
  let ⟨k, hk⟩ := hne; Nat.sInf_mem (s := {k | IsKStarColorable H k}) ⟨k, hk⟩

/-- The extremal star chromatic number $\chi_s^r(d)$. -/
noncomputable def maxStarChromaticNumber (r d : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (n : ℕ) (H : Hypergraph (Fin n)),
    H.IsSubhypergraph (completeUniform r n) ∧ H.maxDegree = d ∧ starChromaticNumber H = k}
lemma maxStarChromaticNumber_def (r d : ℕ) :
    maxStarChromaticNumber r d = sSup {k : ℕ | ∃ (n : ℕ) (H : Hypergraph (Fin n)),
      H.IsSubhypergraph (completeUniform r n) ∧ H.maxDegree = d ∧ starChromaticNumber H = k} :=
  (rfl)

/-- A hypergraph `H` is *`k`-acyclic-colorable* if it admits an acyclic coloring into
`{0, …, k - 1}` on `V(H)`. -/
def IsKAcyclicColorable (H : Hypergraph V) (k : ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ v ∈ V(H), c v < k) ∧ IsAcyclicColoring H c
lemma isKAcyclicColorable_def (H : Hypergraph V) (k : ℕ) :
    IsKAcyclicColorable H k ↔ ∃ c : V → ℕ, (∀ v ∈ V(H), c v < k) ∧ IsAcyclicColoring H c := Iff.rfl
@[grind =] theorem isKAcyclicColorable_iff {H : Hypergraph V} {k : ℕ} :
    IsKAcyclicColorable H k ↔ ∃ c : V → ℕ, (∀ v ∈ V(H), c v < k) ∧ IsAcyclicColoring H c := Iff.rfl

/-- For `1 ≤ k`, `H` is `k`-acyclic-colorable iff it admits an acyclic coloring into `Fin k`. -/
theorem isKAcyclicColorable_iff_fin {H : Hypergraph V} {k : ℕ} (hk : 1 ≤ k) :
    IsKAcyclicColorable H k ↔ ∃ c : V → Fin k, IsAcyclicColoring H c :=
  exists_nat_lt_iff_fin (P := fun c ↦ IsAcyclicColoring H c) hk fun hc hf ↦ hc.comp_of_injOn hf

/-- The *acyclic chromatic number* $\chi_a(H)$. -/
noncomputable def acyclicChromaticNumber (H : Hypergraph V) : ℕ :=
  sInf {k : ℕ | IsKAcyclicColorable H k}
lemma acyclicChromaticNumber_def (H : Hypergraph V) :
    acyclicChromaticNumber H = sInf {k : ℕ | IsKAcyclicColorable H k} := (rfl)

/-- If `H` is `k`-acyclic-colorable, then `acyclicChromaticNumber H ≤ k`. -/
theorem acyclicChromaticNumber_le {H : Hypergraph V} {k : ℕ} (hk : IsKAcyclicColorable H k) :
    acyclicChromaticNumber H ≤ k := Nat.sInf_le hk

/-- If `H` is finitely acyclic-colorable, then `H` is `acyclicChromaticNumber H`-acyclic-colorable.
-/
theorem isKAcyclicColorable_acyclicChromaticNumber {H : Hypergraph V}
    (hne : ∃ k, IsKAcyclicColorable H k) : IsKAcyclicColorable H (acyclicChromaticNumber H) :=
  let ⟨k, hk⟩ := hne; Nat.sInf_mem (s := {k | IsKAcyclicColorable H k}) ⟨k, hk⟩

/-- The extremal acyclic chromatic number $\chi_a^r(d)$. -/
noncomputable def maxAcyclicChromaticNumber (r d : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (n : ℕ) (H : Hypergraph (Fin n)),
    H.IsSubhypergraph (completeUniform r n) ∧ H.maxDegree = d ∧ acyclicChromaticNumber H = k}
lemma maxAcyclicChromaticNumber_def (r d : ℕ) :
    maxAcyclicChromaticNumber r d = sSup {k : ℕ | ∃ (n : ℕ) (H : Hypergraph (Fin n)),
      H.IsSubhypergraph (completeUniform r n) ∧ H.maxDegree = d ∧ acyclicChromaticNumber H = k} :=
  (rfl)

end StarsSunflowersCycles

end Papers.arxiv_2607_06082
