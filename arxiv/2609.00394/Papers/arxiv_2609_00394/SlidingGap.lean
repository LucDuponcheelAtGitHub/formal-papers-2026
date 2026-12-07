module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Ivanov, "Graphs with Long
   Pseudosimilarity Chains under Consecutive Vertex Deletions", arXiv:2609.00394 (v1),
   https://arxiv.org/abs/2609.00394v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2609_00394.Defs

/-!
# Sliding-Gap Removal-Similarity and Join Padding

Formalization of Lemma 2.2 and Lemma 5.3
of Sergey Ivanov's paper *Graphs with Long Pseudosimilarity Chains under Consecutive Vertex
Deletions* (`arXiv:2609.00394v1`), proved under standard Lean axioms:

1. **Sliding-gap lemma (`isRemovalSimilar_slidingGap`)**: if an automorphism $\rho$ of $H$ shifts
   distinct vertices $x_0, \ldots, x_{L-1}$ cyclically via $\rho(x_j) = x_{j+1} \pmod L$, then in
   $G_i = H - \{x_0, \ldots, x_{i-1}\}$ ($1 \le i \le L - 2$) the gap endpoints $x_i$ and
   $x_{L-1}$ are removal-similar, together with canonical stage isomorphisms
   `slidingGapStageIso` and `slidingGapFirstStageIso`.
2. **Join padding (`join_padding_isPseudosimilar`, `join_padding_activeChain`,
   `join_padding_depth_ge`)**: joining $K_t$ to a graph $F$ preserves pseudosimilarity when $F$
   has no universal vertex and preserves active pseudosimilarity chains when no intermediate stage
   graph has a universal vertex.

## Main declarations

- **Sliding-gap lemma and stage isomorphisms**: `slidingGapDeleted`, `slidingGapDeleted_def`,
  `mem_slidingGapDeleted_iff`, `slidingGapDeleted_notMem_of_lt`,
  `isRemovalSimilar_slidingGap_of_notMem`, `isRemovalSimilar_slidingGap`,
  `slidingGap_chain_injective`, `slidingGap_deletedFirst_iff`, `slidingGap_deletedPrefix_iff`,
  `slidingGapFirstStageIso`, `slidingGapFirstStageIso_apply_coe`,
  `slidingGapFirstStageIso_symm_apply_coe`, `slidingGapStageIso`, `slidingGapStageIso_apply_coe`,
  `slidingGapStageIso_symm_apply_coe`.
- **Isomorphism transport and join padding**: `iso_connected_iff`, `iso_isAsymmetric_iff`,
  `not_isUniversal_of_iso`, `joinInduceComplInrIso`, `joinInduceComplInrIso_apply_inl`,
  `joinInduceComplInrIso_apply_inr`, `joinInduceComplInrIso_symm_apply_inl`,
  `joinInduceComplInrIso_symm_apply_inr`, `joinInduceComplSetInrIso`,
  `joinInduceComplSetInrIso_apply_inl`, `joinInduceComplSetInrIso_apply_inr`,
  `joinInduceComplSetInrIso_symm_apply_inl`, `joinInduceComplSetInrIso_symm_apply_inr`,
  `isUniversal_join_top_left_iff`, `join_padding_isPseudosimilar`, `join_padding_stageIso`,
  `join_padding_activeChain`, `join_padding_depth_ge`, `join_padding_connected`,
  `join_padding_connected_of_pos`.

## Source correspondence

- `Long_Pseudosimilarity_Chains_Ivanov_v2.tex`
  (`arXiv:2609.00394v1`):
  - Lemma 2.2 (`\label{lem:sliding-gap}`, lines 99–105) and Appendix A.2
    (`\label{app:sliding-gap}`, lines 440–455): `slidingGapDeleted`,
    `slidingGapDeleted_notMem_of_lt`, `isRemovalSimilar_slidingGap_of_notMem`,
    `isRemovalSimilar_slidingGap`, `slidingGapFirstStageIso`, `slidingGapStageIso`.
  - Lemma 5.3 (`\label{lem:join-padding}`, lines 296–298) and Appendix A.8
    (`\label{app:join-padding}`, lines 537–541): `joinInduceComplInrIso`,
    `joinInduceComplSetInrIso`, `isUniversal_join_top_left_iff`,
    `join_padding_isPseudosimilar`, `join_padding_stageIso`, `join_padding_activeChain`,
    `join_padding_depth_ge`, `join_padding_connected`, `join_padding_connected_of_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_00394

/-! ### 1. Sliding-Gap Lemma and Stage Isomorphisms -/

section SlidingGap

/-- The set of vertices `{x_0, ..., x_{i-1}}` deleted at stage `i` along a `ZMod L`-indexed
family `x`. -/
def slidingGapDeleted {V : Type*} {L : ℕ} (x : ZMod L → V) (i : ℕ) : Set V :=
  {w : V | ∃ j : ℕ, j < i ∧ x j = w}

/-- Definitional unfolding of `slidingGapDeleted`. -/
lemma slidingGapDeleted_def {V : Type*} {L : ℕ} (x : ZMod L → V) (i : ℕ) :
    slidingGapDeleted x i = {w : V | ∃ j : ℕ, j < i ∧ x j = w} := by rfl

/-- Membership characterization for `slidingGapDeleted`. -/
@[simp, grind =]
theorem mem_slidingGapDeleted_iff {V : Type*} {L : ℕ} (x : ZMod L → V) (i : ℕ) (w : V) :
    w ∈ slidingGapDeleted x i ↔ ∃ j : ℕ, j < i ∧ x j = w := by
  rw [slidingGapDeleted_def]
  rfl

/-- For an injective `ZMod L`-indexed family `x`, any vertex `x a` with `i ≤ a < L` lies
outside `slidingGapDeleted x i`. -/
theorem slidingGapDeleted_notMem_of_lt {V : Type*} {L i a : ℕ} {x : ZMod L → V}
    (hx : Function.Injective x) (hia : i ≤ a) (haL : a < L) :
    x a ∉ slidingGapDeleted x i := by
  rintro ⟨j, hj, hxj⟩
  have hcast : (j : ZMod L) = (a : ZMod L) := hx hxj
  rw [ZMod.natCast_eq_natCast_iff'] at hcast
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt haL] at hcast
  omega

/-- Sliding-gap removal-similarity with explicit non-membership proofs: if an automorphism `ρ`
of `H` shifts `x : ZMod L → V` via `ρ (x j) = x (j + 1)` and neither `x i` nor `x (L - 1)` lies
in `slidingGapDeleted x i` (`1 ≤ i < L`), then `x i` and `x (L - 1)` are removal-similar in
`H.induce (slidingGapDeleted x i)ᶜ`. -/
theorem isRemovalSimilar_slidingGap_of_notMem {V : Type*} (H : SimpleGraph V) (ρ : H ≃g H)
    {L i : ℕ} (hi1 : 1 ≤ i) (hiL : i < L) (x : ZMod L → V)
    (hρ : ∀ j : ZMod L, ρ (x j) = x (j + 1)) (hi : x i ∉ slidingGapDeleted x i)
    (hL : x ((L - 1 : ℕ) : ZMod L) ∉ slidingGapDeleted x i) :
    (H.induce (slidingGapDeleted x i)ᶜ).IsRemovalSimilar
      ⟨x i, hi⟩ ⟨x ((L - 1 : ℕ) : ZMod L), hL⟩ := by
  have hpred : ((L - 1 : ℕ) : ZMod L) + 1 = ((0 : ℕ) : ZMod L) := by
    have hL1 : L - 1 + 1 = L := by omega
    norm_cast
    rw [hL1, ZMod.natCast_self]
  have hbij : ∀ v : V,
      v ∈ insert (x ((L - 1 : ℕ) : ZMod L)) (slidingGapDeleted x i) ↔
        ρ v ∈ insert (x i) (slidingGapDeleted x i) := by
    intro v
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · rw [hρ, hpred]
        exact Or.inr ⟨0, hi1, rfl⟩
      · rw [hρ, ← Nat.cast_add_one]
        rcases Nat.lt_or_eq_of_le hj with hj' | rfl
        · exact Or.inr ⟨j + 1, hj', rfl⟩
        · exact Or.inl rfl
    · rintro (hvi | ⟨j, hj, hvj⟩)
      · have hi' : i - 1 + 1 = i := by omega
        have hstep : ρ (x ((i - 1 : ℕ) : ZMod L)) = x i := by
          rw [hρ, ← Nat.cast_add_one, hi']
        rw [← hstep] at hvi
        exact Or.inr ⟨i - 1, by omega, (ρ.injective hvi).symm⟩
      · rcases Nat.eq_zero_or_pos j with rfl | _
        · have hstep : ρ (x ((L - 1 : ℕ) : ZMod L)) = x ((0 : ℕ) : ZMod L) := by
            rw [hρ, hpred]
          rw [← hstep] at hvj
          exact Or.inl (ρ.injective hvj).symm
        · have hj' : j - 1 + 1 = j := by omega
          have hstep : ρ (x ((j - 1 : ℕ) : ZMod L)) = x j := by
            rw [hρ, ← Nat.cast_add_one, hj']
          rw [← hstep] at hvj
          exact Or.inr ⟨j - 1, by omega, ρ.injective hvj⟩
  let eL := SimpleGraph.Iso.induceComplInsert H (slidingGapDeleted x i)
    (x ((L - 1 : ℕ) : ZMod L)) hL
  let ei := SimpleGraph.Iso.induceComplInsert H (slidingGapDeleted x i) (x i) hi
  exact SimpleGraph.IsRemovalSimilar.mk
    (ei.trans ((SimpleGraph.Iso.induceComplOfBij ρ hbij).symm.trans eL.symm))

/-- Sliding-gap lemma: if `x : ZMod L → V` is injective, `ρ : H ≃g H` shifts
`ρ (x j) = x (j + 1)`, and `1 ≤ i ≤ L - 2`, then `x i` and `x (L - 1)` are removal-similar in
`H.induce (slidingGapDeleted x i)ᶜ`. -/
theorem isRemovalSimilar_slidingGap {V : Type*} (H : SimpleGraph V) (ρ : H ≃g H)
    {L i : ℕ} (hi1 : 1 ≤ i) (hiL : i ≤ L - 2) (x : ZMod L → V)
    (hx : Function.Injective x) (hρ : ∀ j : ZMod L, ρ (x j) = x (j + 1)) :
    (H.induce (slidingGapDeleted x i)ᶜ).IsRemovalSimilar
      ⟨x i, slidingGapDeleted_notMem_of_lt hx le_rfl (by omega)⟩
      ⟨x ((L - 1 : ℕ) : ZMod L), slidingGapDeleted_notMem_of_lt hx (by omega) (by omega)⟩ :=
  isRemovalSimilar_slidingGap_of_notMem H ρ hi1 (by omega) x hρ _ _

/-- Injectivity of the active-chain sequence `t ↦ x (t.1 + 1)` for injective `x : ZMod L → V`. -/
theorem slidingGap_chain_injective {V : Type*} {L : ℕ} (x : ZMod L → V)
    (hx : Function.Injective x)
    (v : Fin (L - 2) → {w : V // w ∉ slidingGapDeleted x 1})
    (hv : ∀ t : Fin (L - 2), (v t : V) = x ((t.1 + 1 : ℕ) : ZMod L)) :
    Function.Injective v := by
  intro t₁ t₂ ht
  have hcast : ((t₁.1 + 1 : ℕ) : ZMod L) = ((t₂.1 + 1 : ℕ) : ZMod L) :=
    hx (by rw [← hv t₁, ← hv t₂, Subtype.ext_iff.mp ht])
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  exact Fin.ext (by omega)

/-- Membership in `slidingGapDeleted x 1` together with `deletedFirst v s` (`s ≤ L - 2`) equals
membership in `slidingGapDeleted x (s + 1)`. -/
theorem slidingGap_deletedFirst_iff {V : Type*} {L : ℕ} (x : ZMod L → V)
    (hx : Function.Injective x)
    (v : Fin (L - 2) → {w : V // w ∉ slidingGapDeleted x 1})
    (hv : ∀ t : Fin (L - 2), (v t : V) = x ((t.1 + 1 : ℕ) : ZMod L))
    {s : ℕ} (hs : s ≤ L - 2) (w : V) :
    (w ∈ slidingGapDeleted x 1 ∨
      ∃ hw : w ∉ slidingGapDeleted x 1, ⟨w, hw⟩ ∈ deletedFirst v s) ↔
      w ∈ slidingGapDeleted x (s + 1) := by
  simp only [mem_slidingGapDeleted_iff, mem_deletedFirst_iff]
  constructor
  · rintro (⟨r, hr, rfl⟩ | ⟨_, t, hts, ht⟩)
    · obtain rfl : r = 0 := by omega
      exact ⟨0, by omega, rfl⟩
    · exact ⟨t.1 + 1, by omega, by rw [← hv t, Subtype.ext_iff.mp ht]⟩
  · rintro ⟨r, hr, rfl⟩
    rcases r with _ | r'
    · exact Or.inl ⟨0, Nat.one_pos, rfl⟩
    · have hr_not : x ((r' + 1 : ℕ) : ZMod L) ∉ slidingGapDeleted x 1 :=
        slidingGapDeleted_notMem_of_lt hx (by omega) (by omega)
      have hr' : r' < L - 2 := by omega
      exact Or.inr ⟨hr_not, ⟨r', hr'⟩, by simpa using (by omega : r' < s),
        Subtype.ext (hv ⟨r', hr'⟩)⟩

/-- Membership in `slidingGapDeleted x 1` together with `deletedPrefix v j` equals membership in
`slidingGapDeleted x (j.1 + 1)`. -/
theorem slidingGap_deletedPrefix_iff {V : Type*} {L : ℕ} (x : ZMod L → V)
    (hx : Function.Injective x)
    (v : Fin (L - 2) → {w : V // w ∉ slidingGapDeleted x 1})
    (hv : ∀ t : Fin (L - 2), (v t : V) = x ((t.1 + 1 : ℕ) : ZMod L))
    (j : Fin (L - 2)) (w : V) :
    (w ∈ slidingGapDeleted x 1 ∨
      ∃ hw : w ∉ slidingGapDeleted x 1, ⟨w, hw⟩ ∈ deletedPrefix v j) ↔
      w ∈ slidingGapDeleted x (j.1 + 1) := by
  simpa [deletedFirst_eq_deletedPrefix] using
    slidingGap_deletedFirst_iff x hx v hv (by omega : j.1 ≤ L - 2) w

/-- Canonical graph isomorphism between the graph after deleting the first `s ≤ L - 2` vertices of
`v` from `H.induce (slidingGapDeleted x 1)ᶜ` and `H.induce (slidingGapDeleted x (s + 1))ᶜ`. -/
def slidingGapFirstStageIso {V : Type*} (H : SimpleGraph V) {L : ℕ} (x : ZMod L → V)
    (hx : Function.Injective x)
    (v : Fin (L - 2) → {w : V // w ∉ slidingGapDeleted x 1})
    (hv : ∀ t : Fin (L - 2), (v t : V) = x ((t.1 + 1 : ℕ) : ZMod L))
    {s : ℕ} (hs : s ≤ L - 2) :
    (H.induce (slidingGapDeleted x 1)ᶜ).induce (deletedFirst v s)ᶜ ≃g
      H.induce (slidingGapDeleted x (s + 1))ᶜ where
  toFun y := ⟨y.1.1, fun h ↦ by
    rcases (slidingGap_deletedFirst_iff x hx v hv hs y.1.1).mpr h with h1 | ⟨_, h2⟩
    · exact y.1.2 h1
    · exact y.2 h2⟩
  invFun y := ⟨⟨y.1, fun h1 ↦ y.2 ((slidingGap_deletedFirst_iff x hx v hv hs y.1).mp (Or.inl h1))⟩,
    fun h2 ↦ y.2 ((slidingGap_deletedFirst_iff x hx v hv hs y.1).mp (Or.inr ⟨_, h2⟩))⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_rel_iff' := Iff.rfl

/-- Forward underlying-vertex evaluation of `slidingGapFirstStageIso`. -/
@[simp]
theorem slidingGapFirstStageIso_apply_coe {V : Type*} (H : SimpleGraph V) {L : ℕ}
    (x : ZMod L → V) (hx : Function.Injective x)
    (v : Fin (L - 2) → {w : V // w ∉ slidingGapDeleted x 1})
    (hv : ∀ t : Fin (L - 2), (v t : V) = x ((t.1 + 1 : ℕ) : ZMod L))
    {s : ℕ} (hs : s ≤ L - 2)
    (y : ↥(deletedFirst v s)ᶜ) :
    (slidingGapFirstStageIso H x hx v hv hs y : V) = y.1.1 := by rfl

/-- Inverse underlying-vertex evaluation of `slidingGapFirstStageIso`. -/
@[simp]
theorem slidingGapFirstStageIso_symm_apply_coe {V : Type*} (H : SimpleGraph V) {L : ℕ}
    (x : ZMod L → V) (hx : Function.Injective x)
    (v : Fin (L - 2) → {w : V // w ∉ slidingGapDeleted x 1})
    (hv : ∀ t : Fin (L - 2), (v t : V) = x ((t.1 + 1 : ℕ) : ZMod L))
    {s : ℕ} (hs : s ≤ L - 2)
    (y : {w : V // w ∉ slidingGapDeleted x (s + 1)}) :
    ((slidingGapFirstStageIso H x hx v hv hs).symm y : V) = y.1 := by rfl

/-- Canonical graph isomorphism between stage `j` along `v` in `H.induce (slidingGapDeleted x 1)ᶜ`
and `H.induce (slidingGapDeleted x (j.1 + 1))ᶜ`. -/
def slidingGapStageIso {V : Type*} (H : SimpleGraph V) {L : ℕ} (x : ZMod L → V)
    (hx : Function.Injective x)
    (v : Fin (L - 2) → {w : V // w ∉ slidingGapDeleted x 1})
    (hv : ∀ t : Fin (L - 2), (v t : V) = x ((t.1 + 1 : ℕ) : ZMod L))
    (j : Fin (L - 2)) :
    (H.induce (slidingGapDeleted x 1)ᶜ).induce (deletedPrefix v j)ᶜ ≃g
      H.induce (slidingGapDeleted x (j.1 + 1))ᶜ where
  toFun y := ⟨y.1.1, fun h ↦ by
    rcases (slidingGap_deletedPrefix_iff x hx v hv j y.1.1).mpr h with h1 | ⟨_, h2⟩
    · exact y.1.2 h1
    · exact y.2 h2⟩
  invFun y := ⟨⟨y.1, fun h1 ↦ y.2 ((slidingGap_deletedPrefix_iff x hx v hv j y.1).mp (Or.inl h1))⟩,
    fun h2 ↦ y.2 ((slidingGap_deletedPrefix_iff x hx v hv j y.1).mp (Or.inr ⟨_, h2⟩))⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_rel_iff' := Iff.rfl

/-- Forward underlying-vertex evaluation of `slidingGapStageIso`. -/
@[simp]
theorem slidingGapStageIso_apply_coe {V : Type*} (H : SimpleGraph V) {L : ℕ}
    (x : ZMod L → V) (hx : Function.Injective x)
    (v : Fin (L - 2) → {w : V // w ∉ slidingGapDeleted x 1})
    (hv : ∀ t : Fin (L - 2), (v t : V) = x ((t.1 + 1 : ℕ) : ZMod L))
    (j : Fin (L - 2)) (y : ↥(deletedPrefix v j)ᶜ) :
    (slidingGapStageIso H x hx v hv j y : V) = y.1.1 := by rfl

/-- Inverse underlying-vertex evaluation of `slidingGapStageIso`. -/
@[simp]
theorem slidingGapStageIso_symm_apply_coe {V : Type*} (H : SimpleGraph V) {L : ℕ}
    (x : ZMod L → V) (hx : Function.Injective x)
    (v : Fin (L - 2) → {w : V // w ∉ slidingGapDeleted x 1})
    (hv : ∀ t : Fin (L - 2), (v t : V) = x ((t.1 + 1 : ℕ) : ZMod L))
    (j : Fin (L - 2)) (y : {w : V // w ∉ slidingGapDeleted x (j.1 + 1)}) :
    ((slidingGapStageIso H x hx v hv j).symm y : V) = y.1 := by rfl

end SlidingGap

/-! ### 2. Isomorphism Transport and Join Padding -/

section JoinPadding

/-- Graph isomorphisms preserve and reflect connectedness. -/
theorem iso_connected_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.Connected ↔ H.Connected := by
  refine ⟨fun hG ↦ ?_, fun hH ↦ ?_⟩
  · obtain ⟨v₀⟩ := hG.nonempty
    exact { preconnected := fun x y ↦ by simpa using (hG (e.symm x) (e.symm y)).map e.toHom
            nonempty := ⟨e v₀⟩ }
  · obtain ⟨w₀⟩ := hH.nonempty
    exact { preconnected := fun x y ↦ by simpa using (hH (e x) (e y)).map e.symm.toHom
            nonempty := ⟨e.symm w₀⟩ }

/-- Graph isomorphisms preserve and reflect asymmetry. -/
theorem iso_isAsymmetric_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsAsymmetric ↔ H.IsAsymmetric := by
  rw [SimpleGraph.isAsymmetric_iff, SimpleGraph.isAsymmetric_iff]
  refine ⟨fun ⟨h⟩ ↦ ⟨fun φ₁ φ₂ ↦ RelIso.ext fun w ↦ ?_⟩,
    fun ⟨h⟩ ↦ ⟨fun φ₁ φ₂ ↦ RelIso.ext fun v ↦ ?_⟩⟩
  · have hw := congrArg (fun ψ : G ≃g G ↦ e (ψ (e.symm w)))
      (h ((e.trans φ₁).trans e.symm) ((e.trans φ₂).trans e.symm))
    change e (e.symm (φ₁ (e (e.symm w)))) = e (e.symm (φ₂ (e (e.symm w)))) at hw
    simpa only [e.apply_symm_apply] using hw
  · have hv := congrArg (fun ψ : H ≃g H ↦ e.symm (ψ (e v)))
      (h ((e.symm.trans φ₁).trans e) ((e.symm.trans φ₂).trans e))
    change e.symm (e (φ₁ (e.symm (e v)))) = e.symm (e (φ₂ (e.symm (e v)))) at hv
    simpa only [e.symm_apply_apply] using hv

/-- Absence of universal vertices transfers across graph isomorphisms. -/
theorem not_isUniversal_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hH : ∀ w, ¬ H.IsUniversal w) (v : V) : ¬ G.IsUniversal v := by
  intro hv
  apply hH (e v)
  intro w hne
  have hne' : v ≠ e.symm w := fun h ↦ hne (by simp [h])
  simpa [e.apply_symm_apply] using e.map_adj_iff.mpr (hv hne')

/-- Deleting a right-summand vertex `Sum.inr x` from `(⊤ : SimpleGraph (Fin t)).join F` is
canonically isomorphic to `(⊤ : SimpleGraph (Fin t)).join (F.induce ({x}ᶜ : Set V))`. -/
def joinInduceComplInrIso {V : Type*} (t : ℕ) (F : SimpleGraph V) (x : V) :
    ((⊤ : SimpleGraph (Fin t)).join F).induce ({Sum.inr x}ᶜ : Set (Fin t ⊕ V)) ≃g
      (⊤ : SimpleGraph (Fin t)).join (F.induce ({x}ᶜ : Set V)) where
  toFun
    | ⟨Sum.inl i, _⟩ => Sum.inl i
    | ⟨Sum.inr w, hw⟩ => Sum.inr ⟨w, fun h ↦ hw (congrArg Sum.inr h)⟩
  invFun
    | Sum.inl i => ⟨Sum.inl i, by simp⟩
    | Sum.inr ⟨w, hw⟩ => ⟨Sum.inr w, fun h ↦ hw (Sum.inr_injective h)⟩
  left_inv := by rintro ⟨i | w, hw⟩ <;> rfl
  right_inv := by rintro (i | ⟨w, hw⟩) <;> rfl
  map_rel_iff' := by rintro ⟨i₁ | w₁, h₁⟩ ⟨i₂ | w₂, h₂⟩ <;> simp

/-- Left-summand evaluation of `joinInduceComplInrIso`. -/
@[simp]
theorem joinInduceComplInrIso_apply_inl {V : Type*} (t : ℕ) (F : SimpleGraph V) (x : V)
    (i : Fin t) (h : (Sum.inl i : Fin t ⊕ V) ∈ ({Sum.inr x}ᶜ : Set (Fin t ⊕ V))) :
    joinInduceComplInrIso t F x ⟨Sum.inl i, h⟩ = Sum.inl i := by rfl

/-- Right-summand evaluation of `joinInduceComplInrIso`. -/
@[simp]
theorem joinInduceComplInrIso_apply_inr {V : Type*} (t : ℕ) (F : SimpleGraph V) (x w : V)
    (h : (Sum.inr w : Fin t ⊕ V) ∈ ({Sum.inr x}ᶜ : Set (Fin t ⊕ V))) :
    joinInduceComplInrIso t F x ⟨Sum.inr w, h⟩ =
      Sum.inr ⟨w, fun hw ↦ h (congrArg Sum.inr hw)⟩ := by rfl

/-- Left-summand inverse evaluation of `joinInduceComplInrIso`. -/
@[simp]
theorem joinInduceComplInrIso_symm_apply_inl {V : Type*} (t : ℕ) (F : SimpleGraph V) (x : V)
    (i : Fin t) :
    ((joinInduceComplInrIso t F x).symm (Sum.inl i) : Fin t ⊕ V) = Sum.inl i := by rfl

/-- Right-summand inverse evaluation of `joinInduceComplInrIso`. -/
@[simp]
theorem joinInduceComplInrIso_symm_apply_inr {V : Type*} (t : ℕ) (F : SimpleGraph V) (x : V)
    (w : ({x}ᶜ : Set V)) :
    ((joinInduceComplInrIso t F x).symm (Sum.inr w) : Fin t ⊕ V) = Sum.inr w.1 := by rfl

/-- Deleting a right-summand vertex subset `Sum.inr '' S` from `(⊤ : SimpleGraph (Fin t)).join F`
is canonically isomorphic to `(⊤ : SimpleGraph (Fin t)).join (F.induce Sᶜ)`. -/
def joinInduceComplSetInrIso {V : Type*} (t : ℕ) (F : SimpleGraph V) (S : Set V) :
    ((⊤ : SimpleGraph (Fin t)).join F).induce ((Sum.inr '' S)ᶜ : Set (Fin t ⊕ V)) ≃g
      (⊤ : SimpleGraph (Fin t)).join (F.induce Sᶜ) where
  toFun
    | ⟨Sum.inl i, _⟩ => Sum.inl i
    | ⟨Sum.inr w, hw⟩ => Sum.inr ⟨w, fun h ↦ hw ⟨w, h, rfl⟩⟩
  invFun
    | Sum.inl i => ⟨Sum.inl i, by simp⟩
    | Sum.inr ⟨w, hw⟩ => ⟨Sum.inr w, fun ⟨u, hu, h⟩ ↦ hw (Sum.inr_injective h ▸ hu)⟩
  left_inv := by rintro ⟨i | w, hw⟩ <;> rfl
  right_inv := by rintro (i | ⟨w, hw⟩) <;> rfl
  map_rel_iff' := by rintro ⟨i₁ | w₁, h₁⟩ ⟨i₂ | w₂, h₂⟩ <;> simp

/-- Left-summand evaluation of `joinInduceComplSetInrIso`. -/
@[simp]
theorem joinInduceComplSetInrIso_apply_inl {V : Type*} (t : ℕ) (F : SimpleGraph V) (S : Set V)
    (i : Fin t) (h : (Sum.inl i : Fin t ⊕ V) ∈ ((Sum.inr '' S)ᶜ : Set (Fin t ⊕ V))) :
    joinInduceComplSetInrIso t F S ⟨Sum.inl i, h⟩ = Sum.inl i := by rfl

/-- Right-summand evaluation of `joinInduceComplSetInrIso`. -/
@[simp]
theorem joinInduceComplSetInrIso_apply_inr {V : Type*} (t : ℕ) (F : SimpleGraph V) (S : Set V)
    (w : V) (h : (Sum.inr w : Fin t ⊕ V) ∈ ((Sum.inr '' S)ᶜ : Set (Fin t ⊕ V))) :
    joinInduceComplSetInrIso t F S ⟨Sum.inr w, h⟩ =
      Sum.inr ⟨w, fun hw ↦ h ⟨w, hw, rfl⟩⟩ := by rfl

/-- Left-summand inverse evaluation of `joinInduceComplSetInrIso`. -/
@[simp]
theorem joinInduceComplSetInrIso_symm_apply_inl {V : Type*} (t : ℕ) (F : SimpleGraph V)
    (S : Set V) (i : Fin t) :
    ((joinInduceComplSetInrIso t F S).symm (Sum.inl i) : Fin t ⊕ V) = Sum.inl i := by rfl

/-- Right-summand inverse evaluation of `joinInduceComplSetInrIso`. -/
@[simp]
theorem joinInduceComplSetInrIso_symm_apply_inr {V : Type*} (t : ℕ) (F : SimpleGraph V)
    (S : Set V) (w : (Sᶜ : Set V)) :
    ((joinInduceComplSetInrIso t F S).symm (Sum.inr w) : Fin t ⊕ V) = Sum.inr w.1 := by rfl

/-- Characterization of universal vertices in `(⊤ : SimpleGraph (Fin t)).join F`: every left
vertex `Sum.inl i` is universal, and `Sum.inr w` is universal iff `w` is universal in `F`. -/
theorem isUniversal_join_top_left_iff {V : Type*} (t : ℕ) (F : SimpleGraph V) (z : Fin t ⊕ V) :
    ((⊤ : SimpleGraph (Fin t)).join F).IsUniversal z ↔
      (∃ i, z = Sum.inl i) ∨ (∃ w, z = Sum.inr w ∧ F.IsUniversal w) := by
  rcases z with i | w
  · simp only [Sum.inl.injEq, exists_eq', reduceCtorEq, false_and, exists_false, or_false,
      iff_true]
    rintro (j | y) hne
    · exact Sum.inl_injective.ne_iff.mp hne
    · exact SimpleGraph.join_adj_inl_inr i y
  · simp only [reduceCtorEq, exists_false, Sum.inr.injEq, exists_eq_left', false_or]
    refine ⟨fun hw y hne ↦ ?_, fun hw z hne ↦ ?_⟩
    · exact hw (Sum.inr_injective.ne hne)
    · rcases z with i | y
      · exact SimpleGraph.join_adj_inr_inl w i
      · exact hw (Sum.inr_injective.ne_iff.mp hne)

private lemma exists_inr_eq_of_not_isUniversal {V : Type*} (t : ℕ) {F : SimpleGraph V}
    (huniv : ∀ w, ¬ F.IsUniversal w)
    (ψ : ((⊤ : SimpleGraph (Fin t)).join F) ≃g ((⊤ : SimpleGraph (Fin t)).join F))
    (w : V) : ∃ w' : V, ψ (Sum.inr w) = Sum.inr w' := by
  rcases h : ψ (Sum.inr w) with i | w'
  · exfalso
    have hsim : ((⊤ : SimpleGraph (Fin t)).join F).IsSimilar (Sum.inr w) (Sum.inl i) :=
      SimpleGraph.IsSimilar.mk ψ h
    have huniv' := hsim.isUniversal_iff.mpr
      ((isUniversal_join_top_left_iff t F (Sum.inl i)).mpr (Or.inl ⟨i, rfl⟩))
    rcases (isUniversal_join_top_left_iff t F (Sum.inr w)).mp huniv' with
      ⟨_, hbad⟩ | ⟨w₀, hw₀, hw₀univ⟩
    · exact Sum.inr_ne_inl hbad
    · exact huniv w₀ (Sum.inr_injective hw₀ ▸ hw₀univ)
  · exact ⟨w', rfl⟩

private noncomputable def restrictJoinTopLeftAut {V : Type*} (t : ℕ) {F : SimpleGraph V}
    (huniv : ∀ w, ¬ F.IsUniversal w)
    (φ : ((⊤ : SimpleGraph (Fin t)).join F) ≃g ((⊤ : SimpleGraph (Fin t)).join F)) :
    F ≃g F where
  toFun w := (exists_inr_eq_of_not_isUniversal t huniv φ w).choose
  invFun w' := (exists_inr_eq_of_not_isUniversal t huniv φ.symm w').choose
  left_inv w := @Sum.inr_injective (Fin t) V _ _ <| by
    rw [← (exists_inr_eq_of_not_isUniversal t huniv φ.symm _).choose_spec,
      ← (exists_inr_eq_of_not_isUniversal t huniv φ w).choose_spec, φ.symm_apply_apply]
  right_inv w' := @Sum.inr_injective (Fin t) V _ _ <| by
    rw [← (exists_inr_eq_of_not_isUniversal t huniv φ _).choose_spec,
      ← (exists_inr_eq_of_not_isUniversal t huniv φ.symm w').choose_spec, φ.apply_symm_apply]
  map_rel_iff' {w₁ w₂} := by
    change ((⊤ : SimpleGraph (Fin t)).join F).Adj
      (Sum.inr (exists_inr_eq_of_not_isUniversal t huniv φ w₁).choose)
      (Sum.inr (exists_inr_eq_of_not_isUniversal t huniv φ w₂).choose) ↔ F.Adj w₁ w₂
    rw [← (exists_inr_eq_of_not_isUniversal t huniv φ w₁).choose_spec,
      ← (exists_inr_eq_of_not_isUniversal t huniv φ w₂).choose_spec,
      φ.map_adj_iff, SimpleGraph.join_adj_inr]

private lemma sum_inr_restrictJoinTopLeftAut {V : Type*} (t : ℕ) {F : SimpleGraph V}
    (huniv : ∀ w, ¬ F.IsUniversal w)
    (φ : ((⊤ : SimpleGraph (Fin t)).join F) ≃g ((⊤ : SimpleGraph (Fin t)).join F))
    (w : V) :
    Sum.inr (restrictJoinTopLeftAut t huniv φ w) = φ (Sum.inr w) :=
  (exists_inr_eq_of_not_isUniversal t huniv φ w).choose_spec.symm

/-- Join-padding lemma (part 1): if `u` and `v` are pseudosimilar in `F` and `F` has no universal
vertex, then `Sum.inr u` and `Sum.inr v` are pseudosimilar in `(⊤ : SimpleGraph (Fin t)).join F`
for every `t : ℕ`. -/
theorem join_padding_isPseudosimilar {V : Type*} (t : ℕ) {F : SimpleGraph V} {u v : V}
    (huv : F.IsPseudosimilar u v) (huniv : ∀ w, ¬ F.IsUniversal w) :
    ((⊤ : SimpleGraph (Fin t)).join F).IsPseudosimilar (Sum.inr u) (Sum.inr v) := by
  refine SimpleGraph.IsPseudosimilar.mk ?_ ?_
  · obtain ⟨e⟩ := SimpleGraph.isRemovalSimilar_iff.mp huv.isRemovalSimilar
    exact SimpleGraph.IsRemovalSimilar.mk
      ((joinInduceComplInrIso t F u).trans
        ((SimpleGraph.Iso.joinCongr SimpleGraph.Iso.refl e).trans
          (joinInduceComplInrIso t F v).symm))
  · intro hsim
    obtain ⟨φ, hφ⟩ := SimpleGraph.isSimilar_iff.mp hsim
    apply huv.not_isSimilar
    refine SimpleGraph.IsSimilar.mk (restrictJoinTopLeftAut t huniv φ)
      (@Sum.inr_injective (Fin t) V _ _ ?_)
    rw [sum_inr_restrictJoinTopLeftAut, hφ]

/-- Stage isomorphism for join-padded deletion chains: at step `j`, deleting
`deletedPrefix (fun i ↦ Sum.inr (v i)) j` from `(⊤ : SimpleGraph (Fin t)).join F` is canonically
isomorphic to `(⊤ : SimpleGraph (Fin t)).join (F.induce (deletedPrefix v j)ᶜ)`. -/
def join_padding_stageIso {V : Type*} (t : ℕ) (F : SimpleGraph V) {k : ℕ} (v : Fin k → V)
    (j : Fin k) :
    ((⊤ : SimpleGraph (Fin t)).join F).induce
      (deletedPrefix (fun i ↦ (Sum.inr (v i) : Fin t ⊕ V)) j)ᶜ ≃g
      (⊤ : SimpleGraph (Fin t)).join (F.induce (deletedPrefix v j)ᶜ) := by
  have hdel : deletedPrefix (fun i ↦ (Sum.inr (v i) : Fin t ⊕ V)) j =
      Sum.inr '' deletedPrefix v j := by
    ext (i | w) <;> simp
  let e₁ : ((⊤ : SimpleGraph (Fin t)).join F).induce
      (deletedPrefix (fun i ↦ (Sum.inr (v i) : Fin t ⊕ V)) j)ᶜ ≃g
      ((⊤ : SimpleGraph (Fin t)).join F).induce (Sum.inr '' deletedPrefix v j)ᶜ :=
    SimpleGraph.Iso.induce SimpleGraph.Iso.refl (by rw [hdel]; exact Set.bijOn_id _)
  exact e₁.trans (joinInduceComplSetInrIso t F (deletedPrefix v j))

/-- Join-padding lemma (part 2): if `v` is an active pseudosimilarity chain in `F` and none of the
intermediate stage graphs `F.induce (deletedPrefix v j)ᶜ` has a universal vertex, then
`fun j ↦ Sum.inr (v j)` is an active pseudosimilarity chain in
`(⊤ : SimpleGraph (Fin t)).join F`. -/
theorem join_padding_activeChain {V : Type*} (t : ℕ) {F : SimpleGraph V}
    {k : ℕ} {v : Fin k → V} (hv : IsActivePseudosimilarChain F v)
    (huniv : ∀ j : Fin k, ∀ w, ¬ (F.induce (deletedPrefix v j)ᶜ).IsUniversal w) :
    IsActivePseudosimilarChain ((⊤ : SimpleGraph (Fin t)).join F) (fun j ↦ Sum.inr (v j)) := by
  have hinj : Function.Injective (fun j ↦ (Sum.inr (v j) : Fin t ⊕ V)) :=
    Sum.inr_injective.comp hv.injective
  refine IsActivePseudosimilarChain.mk' hinj fun j ↦ ?_
  let e := join_padding_stageIso t F v j
  obtain ⟨u, hu⟩ := SimpleGraph.hasPseudosimilarMate_iff.mp (hv.hasPseudosimilarMate j)
  have himg : e ⟨Sum.inr (v j), deletedPrefix_notMem_of_injective hinj j⟩ =
      Sum.inr ⟨v j, deletedPrefix_notMem_of_injective hv.injective j⟩ := by rfl
  refine (e.hasPseudosimilarMate_iff _).mpr ?_
  rw [himg]
  exact SimpleGraph.HasPseudosimilarMate.mk (join_padding_isPseudosimilar t hu (huniv j))

/-- Lower bound on `pseudosimilarityDepth` under join-padding with `⊤ : SimpleGraph (Fin t)` for
any active pseudosimilarity chain whose intermediate deletion stages have no universal vertex. -/
theorem join_padding_depth_ge {V : Type*} [Finite V] (t : ℕ)
    {F : SimpleGraph V} {k : ℕ} {v : Fin k → V} (hv : IsActivePseudosimilarChain F v)
    (huniv : ∀ j : Fin k, ∀ w, ¬ (F.induce (deletedPrefix v j)ᶜ).IsUniversal w) :
    k ≤ pseudosimilarityDepth ((⊤ : SimpleGraph (Fin t)).join F) :=
  le_pseudosimilarityDepth (join_padding_activeChain t hv huniv)

/-- Join-padding a connected graph `F` with `⊤ : SimpleGraph (Fin t)` preserves connectedness. -/
theorem join_padding_connected {V : Type*} (t : ℕ) {F : SimpleGraph V} (hF : F.Connected) :
    ((⊤ : SimpleGraph (Fin t)).join F).Connected := by
  obtain ⟨v₀⟩ := hF.nonempty
  have hreach : ∀ z : Fin t ⊕ V, ((⊤ : SimpleGraph (Fin t)).join F).Reachable (Sum.inr v₀) z := by
    rintro (i | w)
    · exact (SimpleGraph.join_adj_inr_inl v₀ i).reachable
    · exact (hF v₀ w).map SimpleGraph.Embedding.joinInr.toHom
  exact { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y), nonempty := ⟨Sum.inr v₀⟩ }

/-- Join-padding with a nonempty clique `⊤ : SimpleGraph (Fin t)` (`0 < t`) produces a connected
graph on `Fin t ⊕ V`. -/
theorem join_padding_connected_of_pos {V : Type*} {t : ℕ} (ht : 0 < t)
    (F : SimpleGraph V) : ((⊤ : SimpleGraph (Fin t)).join F).Connected := by
  let z₀ : Fin t := ⟨0, ht⟩
  have hreach : ∀ z : Fin t ⊕ V,
      ((⊤ : SimpleGraph (Fin t)).join F).Reachable (Sum.inl z₀) z := by
    rintro (i | w)
    · exact (SimpleGraph.preconnected_top z₀ i).map SimpleGraph.Embedding.joinInl.toHom
    · exact (SimpleGraph.join_adj_inl_inr z₀ w).reachable
  exact { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y), nonempty := ⟨Sum.inl z₀⟩ }

end JoinPadding

end Papers.arxiv_2609_00394
