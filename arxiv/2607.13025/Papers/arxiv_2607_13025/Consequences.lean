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

public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2607_13025.Algorithm
public import Papers.arxiv_2607_13025.K11Graph

/-!
# Consequences for Planar Graphs, Color-Critical Gadgets, Peeling, and Conjectures

Formalizes Section 5.1 (Wagner-planar graphs, Corollary 17, The Balanced Four-Color Theorem, and
tightness of $K_{1,1,n-2}$), Sections 1.3 & 6 (color-critical gadgets over all proper subgraphs,
$4$-criticality, triangle-freeness, and lower bounds for the Grötzsch graph and gadget, plus
large-$k$ independent-set peeling), and Conjecture 21 (`\label{conj:grotzsch}`) of Ken-ichi
Kawarabayashi, Hirotaka Yoneda, and Masataka Yoneda, *The Balanced Four-Color Theorem*
(`arXiv:2607.13025v1`).
-/

public section

namespace Papers.arxiv_2607_13025

open SimpleGraph

/-! ### Section 5.1: Planar Graphs, Corollary 17, and The Balanced Four-Color Theorem -/
/-- Every bipartite subgraph $H' \le G[U]$ ($|U| \ge 3$) of a Wagner-planar graph satisfies
$|E(H')| \le 2|U| - 4$ ($\alpha = -4$). -/
theorem bipartite_subgraph_edge_bound_of_isWagnerPlanar {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsWagnerPlanar) (U : Set V) (H' : SimpleGraph U)
    (hle : H' ≤ G.induce U) (hcol : H'.Colorable 2) (hU : 3 ≤ U.ncard) :
    (H'.edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) + (-4) := by
  have hcard : Nat.card U = U.ncard := Nat.card_coe_set_eq U
  have hbound := ncard_edgeSet_le_two_mul_card_sub_four_of_isWagnerPlanar
    (hG.of_isMinor (IsMinor.of_injective_of_adj Subtype.val_injective fun _ _ h ↦ hle h))
    hcol (hcard.symm ▸ hU)
  rw [hcard] at hbound; omega
/-- For planar graphs ($\alpha = -4$), `balancedThreshold n k (-4)` equals
$\left\lceil \frac{n - 2}{k - 2} \right\rceil$. -/
theorem balancedThreshold_planar_eq (n k : ℕ) :
    balancedThreshold n k (-4) = ⌈((n : ℝ) - 2) / ((k : ℝ) - 2)⌉₊ := by
  rw [balancedThreshold_def]; congr 1; push_cast; ring
/-- Algorithmic **Corollary 17** for Wagner-planar graphs. -/
theorem isBalancedColoring_algIter_of_isWagnerPlanar {V : Type*} [Finite V] {k : ℕ}
    (hk : 3 ≤ k) {G : SimpleGraph V} (hG : G.IsWagnerPlanar) (hV : 3 ≤ Nat.card V)
    (φ₀ : G.Coloring (Fin k)) :
    IsBalancedColoring (algIter (-4) (maxAlgLoops (Nat.card V) k) φ₀) (-4) ∧
      ∀ c : Fin k, (colorClass (algIter (-4) (maxAlgLoops (Nat.card V) k) φ₀) c).ncard ≤
        ⌈((Nat.card V : ℝ) - 2) / ((k : ℝ) - 2)⌉₊ :=
  let hbal := isBalancedColoring_algIter_maxAlgLoops hk hV (le_refl (-4))
    (bipartite_subgraph_edge_bound_of_isWagnerPlanar hG) φ₀
  ⟨hbal, fun c ↦ balancedThreshold_planar_eq (Nat.card V) k ▸ hbal c⟩
/-- **Corollary 17** for Wagner-planar graphs: for $k \ge 4$, every Wagner-planar graph on
$n \ge 3$ vertices admits a $k$-coloring with classes $\le \lceil (n - 2) / (k - 2) \rceil$. -/
theorem exists_balanced_coloring_of_isWagnerPlanar {V : Type*} [Finite V] {k : ℕ}
    (hk : 4 ≤ k) {G : SimpleGraph V} (hG : G.IsWagnerPlanar) (hV : 3 ≤ Nat.card V) :
    ∃ φ : G.Coloring (Fin k), IsBalancedColoring φ (-4) ∧
      ∀ c : Fin k, (colorClass φ c).ncard ≤ ⌈((Nat.card V : ℝ) - 2) / ((k : ℝ) - 2)⌉₊ := by
  obtain ⟨φ₀⟩ := (PaperLib.FourColor.IsWagnerPlanar.colorable_four hG).mono hk
  exact ⟨algIter (-4) (maxAlgLoops (Nat.card V) k) φ₀,
    isBalancedColoring_algIter_of_isWagnerPlanar (by omega) hG hV φ₀⟩
/-- For $n \ge 3$, twice the planar $4$-coloring threshold is strictly less than $n$. -/
theorem two_mul_balancedThreshold_four_planar_lt {n : ℕ} (hn : 3 ≤ n) :
    2 * balancedThreshold n 4 (-4) < n := by
  have hdiv : ((n : ℝ) - 2) ≤ 2 * (((n - 1) / 2 : ℕ) : ℝ) := by
    have h1 : ((n - 2 : ℕ) : ℝ) ≤ ((2 * ((n - 1) / 2) : ℕ) : ℝ) := by exact_mod_cast (by omega)
    rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_mul] at h1; simpa using h1
  have hceil : balancedThreshold n 4 (-4) ≤ (n - 1) / 2 := by
    rw [balancedThreshold_planar_eq]; exact Nat.ceil_le.mpr (by linarith)
  omega
/-- For $n \ge 3$, the planar $4$-coloring threshold is strictly less than $n / 2$. -/
theorem balancedThreshold_four_planar_lt_half {n : ℕ} (hn : 3 ≤ n) :
    (balancedThreshold n 4 (-4) : ℝ) < (n : ℝ) / 2 := by
  have hlt : ((2 * balancedThreshold n 4 (-4) : ℕ) : ℝ) < (n : ℝ) := by
    exact_mod_cast two_mul_balancedThreshold_four_planar_lt hn
  push_cast at hlt; linarith
/-- **The Balanced Four-Color Theorem** (Wagner-planar form). -/
theorem balanced_four_color_theorem_wagnerPlanar {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsWagnerPlanar) (hV : 3 ≤ Nat.card V) :
    ∃ φ : G.Coloring (Fin 4), IsBalancedColoring φ (-4) ∧
      ∀ c : Fin 4, (colorClass φ c).ncard ≤ ⌈((Nat.card V : ℝ) - 2) / 2⌉₊ ∧
        2 * (colorClass φ c).ncard < Nat.card V ∧
        ((colorClass φ c).ncard : ℝ) < (Nat.card V : ℝ) / 2 := by
  obtain ⟨φ, hbal, _⟩ := exists_balanced_coloring_of_isWagnerPlanar (le_refl 4) hG hV
  refine ⟨φ, hbal, fun c ↦ ?_⟩
  have hEq : balancedThreshold (Nat.card V) 4 (-4) = ⌈((Nat.card V : ℝ) - 2) / 2⌉₊ := by
    rw [balancedThreshold_planar_eq]; norm_num
  exact ⟨hEq ▸ hbal c,
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hbal c)) (two_mul_balancedThreshold_four_planar_lt hV),
    lt_of_le_of_lt (by exact_mod_cast hbal c) (balancedThreshold_four_planar_lt_half hV)⟩

private lemma k11Graph_adj_mem_inl {m : ℕ} {u v : Fin 2 ⊕ Fin m} (hadj : (k11Graph m).Adj u v) :
    u = Sum.inl 0 ∨ u = Sum.inl 1 ∨ v = Sum.inl 0 ∨ v = Sum.inl 1 := by
  rcases u with i | j <;> rcases v with i' | j'
  · fin_cases i <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
  · fin_cases i <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
  · fin_cases i' <;> [exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))]
  · exact (not_k11Graph_adj_inr_inr j j' hadj).elim

private lemma card_branch_meeting_inl_le_two {W : Type*} [Finite W] {m : ℕ} {H : SimpleGraph W}
    {B : W → Set (Fin 2 ⊕ Fin m)} (hB : IsMinorModel H (k11Graph m) B) :
    ∃ S : Finset W, S.card ≤ 2 ∧ ∀ w₁ w₂ : W, w₁ ∉ S → w₂ ∉ S → ¬ H.Adj w₁ w₂ := by
  classical
  cases nonempty_fintype W
  let S₀ : Finset W := Finset.univ.filter (fun w ↦ Sum.inl 0 ∈ B w)
  let S₁ : Finset W := Finset.univ.filter (fun w ↦ Sum.inl 1 ∈ B w)
  have h1 : ∀ x : Fin 2 ⊕ Fin m, (Finset.univ.filter (fun w ↦ x ∈ B w)).card ≤ 1 := fun x ↦
    Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ by
      by_contra hne; exact Set.disjoint_left.mp (hB.disjoint hne)
        (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2
  refine ⟨S₀ ∪ S₁, le_trans (Finset.card_union_le S₀ S₁) (by
    have h0 : S₀.card ≤ 1 := h1 (Sum.inl 0)
    have h1' : S₁.card ≤ 1 := h1 (Sum.inl 1)
    omega), fun w₁ w₂ hw₁ hw₂ hadj ↦ ?_⟩
  obtain ⟨u, hu, v, hv, hadj_uv⟩ := hB.exists_adj hadj
  rcases k11Graph_adj_mem_inl hadj_uv with rfl | rfl | rfl | rfl
  exacts [hw₁ (Finset.mem_union_left S₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)),
    hw₁ (Finset.mem_union_right S₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)),
    hw₂ (Finset.mem_union_left S₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)),
    hw₂ (Finset.mem_union_right S₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))]

/-- `k11Graph m` ($K_{1,1,m}$) is Wagner-planar. -/
theorem isWagnerPlanar_k11Graph (m : ℕ) : (k11Graph m).IsWagnerPlanar := by
  rw [isWagnerPlanar_iff]; refine ⟨fun h5 ↦ ?_, fun h33 ↦ ?_⟩
  · rcases (isMinor_iff _ _).mp h5 with ⟨B, hB⟩
    obtain ⟨S, hScard, hno⟩ := card_branch_meeting_inl_le_two hB
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_fin]; omega)
    exact hno w₁ w₂ (Finset.mem_sdiff.mp hw₁).2 (Finset.mem_sdiff.mp hw₂).2 hne
  · rcases (isMinor_iff _ _).mp h33 with ⟨B, hB⟩
    obtain ⟨S, hScard, hno⟩ := card_branch_meeting_inl_le_two hB
    let L : Finset (Fin 3 ⊕ Fin 3) := Finset.univ.image Sum.inl
    let R : Finset (Fin 3 ⊕ Fin 3) := Finset.univ.image Sum.inr
    have hL : L.card = 3 := by rw [Finset.card_image_of_injective _ Sum.inl_injective]; simp
    have hR : R.card = 3 := by rw [Finset.card_image_of_injective _ Sum.inr_injective]; simp
    have hL_ne : (L \ S).Nonempty := Finset.card_pos.mp (by have := Finset.le_card_sdiff S L; omega)
    have hR_ne : (R \ S).Nonempty := Finset.card_pos.mp (by have := Finset.le_card_sdiff S R; omega)
    obtain ⟨w₁, hw₁⟩ := hL_ne; obtain ⟨w₂, hw₂⟩ := hR_ne
    rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hw₁).1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hw₂).1 with ⟨b, _, rfl⟩
    exact hno (Sum.inl a) (Sum.inr b)
      (Finset.mem_sdiff.mp hw₁).2 (Finset.mem_sdiff.mp hw₂).2 (Or.inl ⟨rfl, rfl⟩)

/-- **Tightness of Theorem 1 and Corollary 17**: for $m \ge 1$ and $k \ge 3$, every $k$-coloring of
`k11Graph m` has a color class of size $\ge \lceil (n - 2) / (k - 2) \rceil$. -/
theorem exists_colorClass_ge_threshold_k11Graph {m k : ℕ} (hm : 1 ≤ m) (hk : 3 ≤ k)
    (φ : (k11Graph m).Coloring (Fin k)) :
    ∃ c : Fin k, balancedThreshold (Nat.card (Fin 2 ⊕ Fin m)) k (-4) ≤ (colorClass φ c).ncard := by
  by_contra! hall
  let c₀ := φ (Sum.inl 0); let c₁ := φ (Sum.inl 1)
  have hne : c₁ ≠ c₀ := φ.valid (k11Graph_adj_inl_inl 1 0 |>.mpr (by decide))
  let R : Finset (Fin k) := (Finset.univ.erase c₀).erase c₁
  have hR_card : R.card = k - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_fin]; omega
  let B := balancedThreshold (Nat.card (Fin 2 ⊕ Fin m)) k (-4)
  have hB_pos : 1 ≤ B :=
    one_le_balancedThreshold (by rw [natCard_k11Graph_vertex]; omega) hk (le_refl (-4))
  have hsum_le : m ≤ (k - 2) * (B - 1) := by
    rw [← sum_ncard_colorClass_erase_inl_k11Graph φ]
    calc (∑ c ∈ R, (φ.colorClass c).ncard)
        ≤ ∑ _c ∈ R, (B - 1) := Finset.sum_le_sum fun c _ ↦ by
            have := hall c; change (φ.colorClass c).ncard < B at this; omega
      _ = (k - 2) * (B - 1) := by rw [Finset.sum_const, smul_eq_mul, hR_card]
  have hB_def : B = ⌈(m : ℝ) / ((k : ℝ) - 2)⌉₊ := by
    dsimp only [B]; rw [natCard_k11Graph_vertex, balancedThreshold_planar_eq]; congr 1
    push_cast; ring
  have hk2 : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hlt : (B : ℝ) - 1 < (m : ℝ) / ((k : ℝ) - 2) := by
    rw [hB_def]; have := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg m) hk2.le); linarith
  have hm_lt : ((k : ℝ) - 2) * ((B : ℝ) - 1) < (m : ℝ) := by
    have := mul_lt_mul_of_pos_left hlt hk2; rwa [mul_div_cancel₀ _ hk2.ne'] at this
  have hm_le : (m : ℝ) ≤ ((k : ℝ) - 2) * ((B : ℝ) - 1) := by
    have h1 : (m : ℝ) ≤ (((k - 2) * (B - 1) : ℕ) : ℝ) := by exact_mod_cast hsum_le
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub hB_pos] at h1; simpa using h1
  linarith

/-! ### Section 1.3 & Section 6: Color-Critical Gadget, Grötzsch Bound, Peeling & Conjectures -/

/-- A simple graph $H$ is *$k$-chromatic-critical* ($k$-critical) if $\chi(H) = k$ and every proper
subgraph $H' < \top$ satisfies $\chi(H') < k$. Defined locally in this paper namespace because
`PaperLib.Combinatorics.SimpleGraph.ChromaticCritical` does not currently compile on `HEAD`
(failing in pre-existing upstream `CactusGraph.Basic`, `SimpleGraph.Degeneracy`, and
`SimpleGraph.OddGirth`). -/
def IsChromaticCritical {W : Type*} (H : SimpleGraph W) (k : ℕ) : Prop :=
  H.chromaticNumber = k ∧ ∀ H' : H.Subgraph, H' < ⊤ → H'.coe.chromaticNumber < k
/-- Definitional expansion of `IsChromaticCritical`. -/
theorem isChromaticCritical_def {W : Type*} (H : SimpleGraph W) (k : ℕ) :
    IsChromaticCritical H k =
      (H.chromaticNumber = k ∧ ∀ H' : H.Subgraph, H' < ⊤ → H'.coe.chromaticNumber < k) := by rfl
@[simp, grind =] theorem isChromaticCritical_iff {W : Type*} {H : SimpleGraph W} {k : ℕ} :
    IsChromaticCritical H k ↔
      H.chromaticNumber = k ∧ ∀ H' : H.Subgraph, H' < ⊤ → H'.coe.chromaticNumber < k := by rfl

/-- Characterization of $(k + 1)$-chromatic-criticality in terms of $k$-colorability:
`IsChromaticCritical H (k + 1)` holds iff $H$ is not $k$-colorable while every proper subgraph
$H' < \top$ is $k$-colorable (matching Section 1.3 of the paper). -/
theorem isChromaticCritical_succ_iff_colorable {W : Type*} {H : SimpleGraph W} {k : ℕ} :
    IsChromaticCritical H (k + 1) ↔
      ¬ H.Colorable k ∧ ∀ H' : H.Subgraph, H' < ⊤ → H'.coe.Colorable k := by
  classical
  constructor
  · rintro ⟨hchi, hsub⟩
    refine ⟨fun hc ↦ ?_, fun H' hlt ↦ ?_⟩
    · have hle : H.chromaticNumber ≤ (k : ℕ∞) := chromaticNumber_le_iff_colorable.mpr hc
      rw [hchi] at hle; norm_cast at hle; omega
    · have hlt' := hsub H' hlt
      refine chromaticNumber_le_iff_colorable.mp ?_
      cases h : H'.coe.chromaticNumber with
      | top => rw [h] at hlt'; exact (not_top_lt hlt').elim
      | coe m => rw [h] at hlt'; norm_cast at hlt' ⊢; omega
  · rintro ⟨hnot, hsub⟩
    have hsub_lt : ∀ H' : H.Subgraph, H' < ⊤ → H'.coe.chromaticNumber < ((k + 1 : ℕ) : ℕ∞) :=
      fun H' hlt ↦ lt_of_le_of_lt (chromaticNumber_le_iff_colorable.mpr (hsub H' hlt))
        (by norm_cast; omega)
    have hneW : Nonempty W := by
      by_contra hempty; rw [not_nonempty_iff] at hempty
      exact hnot ⟨Coloring.mk (fun w ↦ (IsEmpty.false w).elim) (fun {u} _ ↦ (IsEmpty.false u).elim)⟩
    obtain ⟨v⟩ := hneW
    let J : H.Subgraph := (⊤ : H.Subgraph).deleteVerts {v}
    have hJlt : J < ⊤ := lt_of_le_of_ne le_top fun htop ↦ by
      have hv : v ∈ J.verts := by rw [htop, Subgraph.verts_top]; trivial
      exact hv.2 rfl
    obtain ⟨φ⟩ := hsub J hJlt
    have hcol_succ : H.Colorable (k + 1) := by
      refine ⟨Coloring.mk (fun w ↦ if hw : w = v then Fin.last k else
        (φ ⟨w, ⟨trivial, hw⟩⟩).castSucc) fun {u w} huw ↦ ?_⟩
      by_cases hu : u = v <;> by_cases hw : w = v <;> simp only [hu, hw, ↓reduceDIte]
      · exact (H.ne_of_adj huw (hu.trans hw.symm)).elim
      · exact (Fin.castSucc_lt_last _).ne.symm
      · exact (Fin.castSucc_lt_last _).ne
      · exact (Fin.castSucc_injective k).ne (φ.valid ⟨⟨trivial, hu⟩, ⟨trivial, hw⟩, huw⟩)
    have hle : H.chromaticNumber ≤ ((k + 1 : ℕ) : ℕ∞) :=
      chromaticNumber_le_iff_colorable.mpr hcol_succ
    have hnle : ¬ H.chromaticNumber ≤ (k : ℕ∞) := fun h ↦
      hnot (chromaticNumber_le_iff_colorable.mp h)
    refine ⟨?_, hsub_lt⟩
    cases h : H.chromaticNumber with
    | top => rw [h] at hle; simp at hle
    | coe m => rw [h] at hle hnle; norm_cast at hle hnle ⊢; omega

/-- A non-$k$-colorable graph with no isolated vertices whose every single-edge deletion is
$k$-colorable is $(k + 1)$-chromatic-critical. -/
theorem isChromaticCritical_succ_of_forall_deleteEdges {W : Type*} {H : SimpleGraph W} {k : ℕ}
    (hnot : ¬ H.Colorable k) (hno_iso : ∀ v : W, ∃ w : W, H.Adj v w)
    (hdel : ∀ u v : W, H.Adj u v →
      (H.deleteEdges {s(u, v)}).Colorable k) : IsChromaticCritical H (k + 1) := by
  refine isChromaticCritical_succ_iff_colorable.mpr ⟨hnot, fun H' hlt ↦ ?_⟩
  have hex : ∃ u v : W, H.Adj u v ∧ ¬ H'.Adj u v := by
    by_cases hv : ∀ v : W, v ∈ H'.verts
    · by_contra! hall; apply hlt.ne; ext u v
      · simp only [Subgraph.verts_top, Set.mem_univ, iff_true]; exact hv u
      · exact ⟨fun h ↦ Subgraph.top_adj.mpr (H'.adj_sub h),
        fun h ↦ hall u v (Subgraph.top_adj.mp h)⟩
    · push Not at hv; obtain ⟨v, hv⟩ := hv; obtain ⟨w, hvw⟩ := hno_iso v
      exact ⟨v, w, hvw, fun h ↦ hv (H'.edge_vert h)⟩
  obtain ⟨u, v, huv, hnot'⟩ := hex; obtain ⟨ψ⟩ := hdel u v huv
  refine ⟨Coloring.mk (fun x : H'.verts ↦ ψ x.1) fun {x y} hxy ↦ ψ.valid ?_⟩
  have hxy' : H'.Adj x.1 y.1 := hxy
  refine H.deleteEdges_adj.mpr ⟨H'.adj_sub hxy', fun he ↦ ?_⟩
  rcases Sym2.eq_iff.mp he with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact hnot' (by rwa [← hx, ← hy])
  · exact hnot' (by rw [← hy, ← hx]; exact H'.adj_symm hxy')

/-- Deleting any edge of a $(k + 1)$-chromatic-critical graph yields a $k$-colorable graph. -/
theorem IsChromaticCritical.deleteEdges_colorable {W : Type*} {H : SimpleGraph W} {k : ℕ}
    (hcrit : IsChromaticCritical H (k + 1)) {a b : W} (hab : H.Adj a b) :
    (H.deleteEdges {s(a, b)}).Colorable k := by
  let H' : H.Subgraph :=
    { verts := Set.univ, Adj := (H.deleteEdges {s(a, b)}).Adj, adj_sub := fun h ↦ h.1,
      edge_vert := fun _ ↦ Set.mem_univ _, symm := (H.deleteEdges {s(a, b)}).symm }
  have hlt : H' < ⊤ := lt_of_le_of_ne le_top fun htop ↦ by
    have h1 : H'.Adj a b := by rw [htop, Subgraph.top_adj]; exact hab
    exact (H.deleteEdges_adj.mp h1).2 rfl
  obtain ⟨ψ⟩ := (isChromaticCritical_succ_iff_colorable.mp hcrit).2 H' hlt
  exact ⟨Coloring.mk (fun v : W ↦ ψ ⟨v, Set.mem_univ v⟩) fun hadj ↦ ψ.valid hadj⟩

/-- If $H$ is not $k$-colorable, any $k$-coloring of $H \setminus \{s(a, b)\}$ identifies $a, b$. -/
theorem color_eq_of_not_colorable_of_deleteEdges {W : Type*} {H : SimpleGraph W} {k : ℕ}
    (hnot : ¬ H.Colorable k) (a b : W) (ψ : (H.deleteEdges {s(a, b)}).Coloring (Fin k)) :
    ψ a = ψ b := by
  by_contra hne; refine hnot ⟨Coloring.mk ψ fun {u v} hadj ↦ ?_⟩
  by_cases he : s(u, v) = s(a, b)
  · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hne, Ne.symm hne]
  · exact ψ.valid (H.deleteEdges_adj.mpr ⟨hadj, he⟩)

/-- The **color-critical gadget graph** (Figure 2): delete $\{a, b\}$ from $H$, add `Sum.inr none`
adjacent to `Sum.inl a`, and glue $K_{2,t}$ on `Sum.inl b` and `Sum.inr none`. -/
def criticalGadgetGraph {W : Type*} (H : SimpleGraph W) (a b : W) (t : ℕ) :
    SimpleGraph (W ⊕ Option (Fin t)) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => (H.deleteEdges {s(a, b)}).Adj u v
    | Sum.inl u, Sum.inr none | Sum.inr none, Sum.inl u => u = a
    | Sum.inl u, Sum.inr (some _) | Sum.inr (some _), Sum.inl u => u = b
    | Sum.inr none, Sum.inr (some _) | Sum.inr (some _), Sum.inr none => True
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by rintro (_ | (_ | _)) (_ | (_ | _)) <;> simp [adj_comm]⟩
  loopless := ⟨by rintro (_ | (_ | _)) <;> simp⟩

private lemma natCard_criticalGadgetGraph_vertex {W : Type*} [Finite W] (t : ℕ) :
    Nat.card (W ⊕ Option (Fin t)) = Nat.card W + t + 1 := by
  cases nonempty_fintype W
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Option (Fin t)), Fintype.card_option,
    Fintype.card_fin, Nat.add_assoc]

/-- If $H \setminus \{s(a, b)\}$ is $k$-colorable ($k \ge 3$), so is `criticalGadgetGraph`. -/
theorem colorable_criticalGadgetGraph_of_deleteEdges {W : Type*} {H : SimpleGraph W}
    (a b : W) (t : ℕ) {k : ℕ} (hk : 3 ≤ k) (hdel : (H.deleteEdges {s(a, b)}).Colorable k) :
    (criticalGadgetGraph H a b t).Colorable k := by
  classical
  obtain ⟨ψ⟩ := hdel
  let c_new : Fin k := if ψ a = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hca : c_new ≠ ψ a := by
    dsimp only [c_new]; split_ifs with h
    · rw [h]; intro hEq; exact Nat.noConfusion (congrArg Fin.val hEq)
    · exact Ne.symm h
  have hR_ne : ((Finset.univ.erase (ψ b)).erase c_new : Finset (Fin k)).Nonempty := by
    rw [← Finset.card_pos]
    have h2 : (Finset.univ.erase (ψ b) : Finset (Fin k)).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ (ψ b)), Finset.card_fin]
    have := Finset.pred_card_le_card_erase (s := Finset.univ.erase (ψ b)) (a := c_new); omega
  let c_part : Fin k := hR_ne.choose
  have hc1 : c_part ≠ c_new := (Finset.mem_erase.mp hR_ne.choose_spec).1
  have hc2 : c_part ≠ ψ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hR_ne.choose_spec).2).1
  refine ⟨Coloring.mk (fun x : W ⊕ Option (Fin t) ↦
    match x with | Sum.inl u => ψ u | Sum.inr none => c_new | Sum.inr (some _) => c_part) ?_⟩
  rintro (u | (_ | j)) (v | (_ | j')) hadj
  all_goals dsimp only [criticalGadgetGraph] at hadj
  all_goals subst_vars
  exacts [ψ.valid hadj, hca.symm, hc2.symm, hca, hc1.symm, hc2, hc1]

/-- If $H$ is $(k + 1)$-chromatic-critical ($k \ge 3$) and $H.\mathrm{Adj}\, a\, b$, then
`criticalGadgetGraph H a b t` is $k$-colorable. -/
theorem IsChromaticCritical.colorable_criticalGadgetGraph {W : Type*} {H : SimpleGraph W} {k : ℕ}
    (hk : 3 ≤ k) (hcrit : IsChromaticCritical H (k + 1)) {a b : W} (hab : H.Adj a b) (t : ℕ) :
    (criticalGadgetGraph H a b t).Colorable k :=
  colorable_criticalGadgetGraph_of_deleteEdges a b t hk (hcrit.deleteEdges_colorable hab)

/-- When $H$ is not $k$-colorable, every $k$-coloring $\varphi$ of `criticalGadgetGraph H a b t`
assigns the same color to `Sum.inl a`, `Sum.inl b` and a distinct color to `Sum.inr none`. -/
theorem color_ne_on_criticalGadgetGraph {W : Type*} {H : SimpleGraph W} {k : ℕ}
    (hnot : ¬ H.Colorable k) (a b : W) (t : ℕ)
    (φ : (criticalGadgetGraph H a b t).Coloring (Fin k)) :
    φ (Sum.inl a) = φ (Sum.inl b) ∧ φ (Sum.inl b) ≠ φ (Sum.inr none) :=
  let hab := color_eq_of_not_colorable_of_deleteEdges hnot a b
    (Coloring.mk (fun u ↦ φ (Sum.inl u)) fun hadj ↦ φ.valid hadj)
  ⟨hab, hab ▸ φ.valid (show (criticalGadgetGraph H a b t).Adj (Sum.inl a) (Sum.inr none) from rfl)⟩

/-- **Color-critical gadget lower bound**: for $k \ge 3$ and non-$k$-colorable $H$, every
$k$-coloring of `criticalGadgetGraph H a b t` has a color class of size $\ge t / (k - 2)$. -/
theorem exists_colorClass_ge_criticalGadgetGraph {W : Type*} [Finite W] {H : SimpleGraph W}
    {k : ℕ} (hk : 3 ≤ k) (hnot : ¬ H.Colorable k) (a b : W) (t : ℕ)
    (φ : (criticalGadgetGraph H a b t).Coloring (Fin k)) :
    ∃ c : Fin k, c ≠ φ (Sum.inl b) ∧ c ≠ φ (Sum.inr none) ∧
      (t : ℝ) / ((k : ℝ) - 2) ≤ ((colorClass φ c).ncard : ℝ) := by
  classical
  cases nonempty_fintype W
  obtain ⟨_, hbc⟩ := color_ne_on_criticalGadgetGraph hnot a b t φ
  let cb := φ (Sum.inl b); let cc := φ (Sum.inr none)
  let R : Finset (Fin k) := (Finset.univ.erase cb).erase cc
  have hR_card : R.card = k - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ cb), Finset.card_fin]; omega
  have ht_le : t ≤ ∑ c ∈ R, (colorClass φ c).ncard := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := fun j : Fin t ↦ φ (Sum.inr (some j)))
      (s := (Finset.univ : Finset (Fin t))) (t := R) fun j _ ↦
        Finset.mem_erase.mpr ⟨φ.valid (show (criticalGadgetGraph H a b t).Adj
          (Sum.inr (some j)) (Sum.inr none) from trivial),
          Finset.mem_erase.mpr ⟨φ.valid (show (criticalGadgetGraph H a b t).Adj
            (Sum.inr (some j)) (Sum.inl b) from rfl), Finset.mem_univ _⟩⟩
    rw [Finset.card_fin] at hsum
    exact hsum.le.trans (Finset.sum_le_sum fun c _ ↦ by
      rw [Set.ncard_eq_toFinset_card']
      exact Finset.card_le_card_of_injOn (fun j ↦ Sum.inr (some j))
        (fun j hj ↦ Set.mem_toFinset.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Option.some.inj (Sum.inr.inj h)))
  by_contra! hall
  have hR_real : (R.card : ℝ) = (k : ℝ) - 2 := by
    rw [hR_card, Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]
  have hsum_lt : (∑ c ∈ R, ((colorClass φ c).ncard : ℝ)) < ∑ _c ∈ R, ((t : ℝ) / ((k : ℝ) - 2)) :=
    Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) fun c hc ↦
      hall c (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1 (Finset.mem_erase.mp hc).1
  have hk2 : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [Finset.sum_const, nsmul_eq_mul, hR_real, mul_div_cancel₀ _ hk2.ne'] at hsum_lt
  have ht_real : (t : ℝ) ≤ ∑ c ∈ R, ((colorClass φ c).ncard : ℝ) := by exact_mod_cast ht_le
  linarith

/-- **Color-critical gadget lower bound** directly from `IsChromaticCritical H (k + 1)`. -/
theorem IsChromaticCritical.exists_colorClass_ge_criticalGadgetGraph {W : Type*} [Finite W]
    {H : SimpleGraph W} {k : ℕ} (hk : 3 ≤ k) (hcrit : IsChromaticCritical H (k + 1))
    (a b : W) (t : ℕ) (φ : (criticalGadgetGraph H a b t).Coloring (Fin k)) :
    ∃ c : Fin k, c ≠ φ (Sum.inl b) ∧ c ≠ φ (Sum.inr none) ∧
      (t : ℝ) / ((k : ℝ) - 2) ≤ ((colorClass φ c).ncard : ℝ) :=
  Papers.arxiv_2607_13025.exists_colorClass_ge_criticalGadgetGraph hk
    (isChromaticCritical_succ_iff_colorable.mp hcrit).1 a b t φ

/-- The $11$-vertex Grötzsch graph (Mycielskian of $C_5$) on `Fin 11`. Defined locally in this
paper namespace because `PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring` does
not currently compile on `HEAD` (failing in pre-existing upstream `Topology.Path.Arc`,
`FrameworkGlobalRigidity.Henneberg`, and `StructuralDecomposition.KostochkaYancey`). -/
def grotzschGraph : SimpleGraph (Fin 11) where
  Adj u v := (u.val < 5 ∧ v.val < 5 ∧ ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)) ∨
    (u.val < 5 ∧ 5 ≤ v.val ∧ v.val < 10 ∧
      ((u.val + 1) % 5 = v.val - 5 ∨ (v.val - 5 + 1) % 5 = u.val)) ∨
    (5 ≤ u.val ∧ u.val < 10 ∧ v.val < 5 ∧
      ((v.val + 1) % 5 = u.val - 5 ∨ (u.val - 5 + 1) % 5 = v.val)) ∨
    (u.val = 10 ∧ 5 ≤ v.val ∧ v.val < 10) ∨ (5 ≤ u.val ∧ u.val < 10 ∧ v.val = 10)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h <;> tauto⟩
  loopless := ⟨fun _ h ↦ by omega⟩
/-- Definitional expansion of `grotzschGraph`. -/
theorem grotzschGraph_def :
    grotzschGraph = SimpleGraph.mk (fun u v : Fin 11 ↦
      (u.val < 5 ∧ v.val < 5 ∧ ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)) ∨
      (u.val < 5 ∧ 5 ≤ v.val ∧ v.val < 10 ∧
        ((u.val + 1) % 5 = v.val - 5 ∨ (v.val - 5 + 1) % 5 = u.val)) ∨
      (5 ≤ u.val ∧ u.val < 10 ∧ v.val < 5 ∧
        ((v.val + 1) % 5 = u.val - 5 ∨ (u.val - 5 + 1) % 5 = v.val)) ∨
      (u.val = 10 ∧ 5 ≤ v.val ∧ v.val < 10) ∨ (5 ≤ u.val ∧ u.val < 10 ∧ v.val = 10))
      ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h <;> tauto⟩ ⟨fun _ h ↦ by omega⟩ := by rfl
@[simp, grind =] theorem grotzschGraph_adj {u v : Fin 11} :
    grotzschGraph.Adj u v ↔
      (u.val < 5 ∧ v.val < 5 ∧ ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)) ∨
      (u.val < 5 ∧ 5 ≤ v.val ∧ v.val < 10 ∧
        ((u.val + 1) % 5 = v.val - 5 ∨ (v.val - 5 + 1) % 5 = u.val)) ∨
      (5 ≤ u.val ∧ u.val < 10 ∧ v.val < 5 ∧
        ((v.val + 1) % 5 = u.val - 5 ∨ (u.val - 5 + 1) % 5 = v.val)) ∨
      (u.val = 10 ∧ 5 ≤ v.val ∧ v.val < 10) ∨ (5 ≤ u.val ∧ u.val < 10 ∧ v.val = 10) := by rfl
/-- Decidable adjacency for the $11$-vertex Grötzsch graph. -/
local instance instDecidableRelGrotzschGraphAdj : DecidableRel grotzschGraph.Adj := fun u v ↦ by
  rw [grotzschGraph_adj]; infer_instance

/-- The $11$-vertex Grötzsch graph is triangle-free. -/
theorem cliqueFree_three_grotzschGraph : grotzschGraph.CliqueFree 3 := by
  intro s hs; obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
  have h1 := grotzschGraph_adj.mp (hs.1 (by simp) (by simp) hab)
  have h2 := grotzschGraph_adj.mp (hs.1 (by simp) (by simp) hac)
  have h3 := grotzschGraph_adj.mp (hs.1 (by simp) (by simp) hbc)
  have := a.isLt; have := b.isLt; have := c.isLt; omega

/-- The $11$-vertex Grötzsch graph is not $3$-colorable. -/
theorem not_colorable_three_grotzschGraph : ¬ grotzschGraph.Colorable 3 := by
  rintro ⟨c⟩
  have hsh : ∀ i : Fin 5, c ⟨i.val + 5, by omega⟩ ≠ c 10 := fun i ↦ c.valid
    (grotzschGraph_adj.mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp, by simp; omega, rfl⟩)))))
  let c' : Fin 5 → Fin 3 := fun i ↦
    if c ⟨i.val, by omega⟩ = c 10 then c ⟨i.val + 5, by omega⟩ else c ⟨i.val, by omega⟩
  have hc'_ne : ∀ i : Fin 5, c' i ≠ c 10 := fun i ↦ by
    dsimp [c']; split_ifs with h; exacts [hsh i, h]
  have hc'_adj : ∀ i j : Fin 5, (i.val + 1) % 5 = j.val → c' i ≠ c' j := fun i j hij ↦ by
    have hij_g : grotzschGraph.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ :=
      grotzschGraph_adj.mpr (Or.inl ⟨i.isLt, j.isLt, Or.inl hij⟩)
    have hish : grotzschGraph.Adj ⟨i.val + 5, by omega⟩ ⟨j.val, by omega⟩ := grotzschGraph_adj.mpr
      (Or.inr (Or.inr (Or.inl ⟨by simp, by simp; omega, j.isLt, Or.inr (by simpa using hij)⟩)))
    have hjsh : grotzschGraph.Adj ⟨i.val, by omega⟩ ⟨j.val + 5, by omega⟩ := grotzschGraph_adj.mpr
      (Or.inr (Or.inl ⟨i.isLt, by simp, by simp; omega, Or.inl (by simpa using hij)⟩))
    dsimp [c']; split_ifs with hi hj hj
    exacts [(c.valid hij_g (hi.trans hj.symm)).elim, c.valid hish, c.valid hjsh, c.valid hij_g]
  have htwo : ∀ x y z : Fin 3, x ≠ c 10 → y ≠ c 10 → z ≠ c 10 → x ≠ y → y ≠ z → x = z := by
    intro x y z; generalize c 10 = d
    fin_cases d <;> fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
  have h02 := htwo _ _ _ (hc'_ne 0) (hc'_ne 1) (hc'_ne 2) (hc'_adj 0 1 rfl) (hc'_adj 1 2 rfl)
  have h24 := htwo _ _ _ (hc'_ne 2) (hc'_ne 3) (hc'_ne 4) (hc'_adj 2 3 rfl) (hc'_adj 3 4 rfl)
  exact hc'_adj 4 0 rfl (h02.trans h24).symm

private def grotzschRotPow (r : Fin 5) (x : Fin 11) : Fin 11 :=
  if x.val < 5 then ⟨(x.val + r.val) % 5, by omega⟩
  else if x.val < 10 then ⟨(x.val - 5 + r.val) % 5 + 5, by omega⟩ else 10
private def grotzschBaseEdge : Fin 4 → Fin 11 × Fin 11
  | 0 => (0, 1) | 1 => (5, 10) | 2 => (0, 6) | 3 => (0, 9)
private def grotzschBaseColor (k : Fin 4) (x : Fin 11) : Fin 3 :=
  match k.val, x.val with
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 0 | 0, 4 => 1
  | 0, 5 => 2 | 0, 6 => 2 | 0, 7 => 2 | 0, 8 => 2 | 0, 9 => 2 | 0, _ => 0
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 2 | 1, 3 => 1 | 1, 4 => 2
  | 1, 5 => 0 | 1, 6 => 1 | 1, 7 => 2 | 1, 8 => 1 | 1, 9 => 2 | 1, _ => 0
  | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 1 | 2, 3 => 0 | 2, 4 => 2
  | 2, 5 => 0 | 2, 6 => 0 | 2, 7 => 1 | 2, 8 => 0 | 2, 9 => 1 | 2, _ => 2
  | _, 0 => 0 | _, 1 => 2 | _, 2 => 0 | _, 3 => 1 | _, 4 => 2
  | _, 5 => 0 | _, 6 => 1 | _, 7 => 0 | _, 8 => 1 | _, 9 => 0 | _, _ => 2
private lemma grotzschRotPow_spec :
    (∀ (r : Fin 5) (u v : Fin 11), grotzschGraph.Adj u v →
      grotzschGraph.Adj (grotzschRotPow r u) (grotzschRotPow r v)) ∧
    (∀ (r : Fin 5) (u v : Fin 11), grotzschRotPow r u = grotzschRotPow r v → u = v) := by decide
private lemma grotzschBaseColor_valid : ∀ (k : Fin 4) (x y : Fin 11), grotzschGraph.Adj x y →
    ¬ ((x = (grotzschBaseEdge k).1 ∧ y = (grotzschBaseEdge k).2) ∨
        (x = (grotzschBaseEdge k).2 ∧ y = (grotzschBaseEdge k).1)) →
    grotzschBaseColor k x ≠ grotzschBaseColor k y := by decide
private lemma grotzschEdge_orbit : ∀ (u v : Fin 11), grotzschGraph.Adj u v →
    ∃ (k : Fin 4) (r : Fin 5),
      (grotzschRotPow r u = (grotzschBaseEdge k).1 ∧ grotzschRotPow r v = (grotzschBaseEdge k).2) ∨
      (grotzschRotPow r u = (grotzschBaseEdge k).2 ∧ grotzschRotPow r v = (grotzschBaseEdge k).1) :=
  by decide

/-- The $11$-vertex Grötzsch graph is $4$-chromatic-critical
(`IsChromaticCritical grotzschGraph 4`). -/
theorem isChromaticCritical_grotzschGraph : IsChromaticCritical grotzschGraph 4 := by
  refine isChromaticCritical_succ_of_forall_deleteEdges not_colorable_three_grotzschGraph
    (by decide) fun u v huv ↦ ?_
  obtain ⟨k, r, horb⟩ := grotzschEdge_orbit u v huv
  refine ⟨Coloring.mk (fun x ↦ grotzschBaseColor k (grotzschRotPow r x)) fun {x y} hxy ↦ ?_⟩
  obtain ⟨hxy_adj, hxy_ne⟩ := grotzschGraph.deleteEdges_adj.mp hxy
  refine grotzschBaseColor_valid k _ _ (grotzschRotPow_spec.1 r x y hxy_adj) fun hpair ↦ hxy_ne ?_
  have hinj := grotzschRotPow_spec.2 r
  rcases horb with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hpair with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [hinj x u (hx.trans hu.symm), hinj y v (hy.trans hv.symm)]; rfl
  · rw [hinj x v (hx.trans hv.symm), hinj y u (hy.trans hu.symm), Sym2.eq_swap]; rfl
  · rw [hinj x v (hx.trans hv.symm), hinj y u (hy.trans hu.symm), Sym2.eq_swap]; rfl
  · rw [hinj x u (hx.trans hu.symm), hinj y v (hy.trans hv.symm)]; rfl

/-- Non-vacuity: `criticalGadgetGraph grotzschGraph 0 6 t` is $3$-colorable for all $t$. -/
theorem colorable_three_grotzschGadget (t : ℕ) :
    (criticalGadgetGraph grotzschGraph 0 6 t).Colorable 3 :=
  isChromaticCritical_grotzschGraph.colorable_criticalGadgetGraph (le_refl 3)
    (by decide : grotzschGraph.Adj 0 6) t

private lemma not_triangle_criticalGadgetGraph {W : Type*} {H : SimpleGraph W}
    (htf : H.CliqueFree 3) {a b : W} (hab : a ≠ b) (t : ℕ) {x y z : W ⊕ Option (Fin t)}
    (hxy : (criticalGadgetGraph H a b t).Adj x y) (hxz : (criticalGadgetGraph H a b t).Adj x z)
    (hyz : (criticalGadgetGraph H a b t).Adj y z) : False := by
  classical
  rcases x with u | (_ | j) <;> rcases y with v | (_ | j') <;> rcases z with w | (_ | j'')
  · refine htf {u, v, w} ⟨fun p hp q hq hpq ↦ ?_, Finset.card_eq_three.mpr
      ⟨u, v, w, H.ne_of_adj hxy.1, H.ne_of_adj hxz.1, H.ne_of_adj hyz.1, rfl⟩⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    exacts [(hpq rfl).elim, hxy.1, hxz.1, hxy.1.symm, (hpq rfl).elim, hyz.1,
      hxz.1.symm, hyz.1.symm, (hpq rfl).elim]
  all_goals dsimp only [criticalGadgetGraph] at hxy hxz hyz
  all_goals subst_vars
  all_goals try contradiction
  all_goals try exact H.ne_of_adj hxy.1 rfl
  all_goals try exact H.ne_of_adj hxz.1 rfl
  all_goals exact H.ne_of_adj hyz.1 rfl

/-- The Grötzsch gadget `criticalGadgetGraph grotzschGraph 0 6 t` is triangle-free. -/
theorem cliqueFree_three_grotzschGadget (t : ℕ) :
    (criticalGadgetGraph grotzschGraph 0 6 t).CliqueFree 3 := by
  intro s hs; obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hs.2
  exact not_triangle_criticalGadgetGraph cliqueFree_three_grotzschGraph (by decide) t
    (hs.1 (by simp) (by simp) hxy) (hs.1 (by simp) (by simp) hxz) (hs.1 (by simp) (by simp) hyz)

/-- **Grötzsch gadget lower bound** (Figure 2): every $3$-coloring of
`criticalGadgetGraph grotzschGraph 0 6 t` ($n = t + 12$) has a color class $\ge t + 2 = n - 10$. -/
theorem exists_colorClass_ge_grotzschGadget (t : ℕ)
    (φ : (criticalGadgetGraph grotzschGraph 0 6 t).Coloring (Fin 3)) :
    ∃ c : Fin 3, t + 2 ≤ (colorClass φ c).ncard ∧
      Nat.card (Fin 11 ⊕ Option (Fin t)) - 10 ≤ (colorClass φ c).ncard := by
  classical
  have hcard : Nat.card (Fin 11 ⊕ Option (Fin t)) = t + 12 := by
    rw [natCard_criticalGadgetGraph_vertex, Nat.card_fin]; omega
  obtain ⟨h06_eq, h6c_ne⟩ :=
    color_ne_on_criticalGadgetGraph not_colorable_three_grotzschGraph 0 6 t φ
  let cb := φ (Sum.inl 6); let cc := φ (Sum.inr none)
  let R : Finset (Fin 3) := (Finset.univ.erase cb).erase cc
  have hR_card : R.card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h6c_ne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ cb), Finset.card_fin]
  obtain ⟨c₃, hc₃_eq⟩ := Finset.card_eq_one.mp hR_card
  have huniq : ∀ x : Fin 3, x ≠ cb → x ≠ cc → x = c₃ := fun x h1 h2 ↦ Finset.mem_singleton.mp
    (hc₃_eq ▸ Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩)
  have hpart : ∀ j : Fin t, φ (Sum.inr (some j)) = c₃ := fun j ↦
    huniq _ (φ.valid (show (criticalGadgetGraph grotzschGraph 0 6 t).Adj
      (Sum.inr (some j)) (Sum.inl 6) from rfl))
      (φ.valid (show (criticalGadgetGraph grotzschGraph 0 6 t).Adj
        (Sum.inr (some j)) (Sum.inr none) from trivial))
  have hadj_del : ∀ u v : Fin 11, grotzschGraph.Adj u v →
      s(u, v) ≠ s((0 : Fin 11), (6 : Fin 11)) → φ (Sum.inl u) ≠ φ (Sum.inl v) :=
    fun u v hadj hne ↦ φ.valid (grotzschGraph.deleteEdges_adj.mpr ⟨hadj, hne⟩)
  have hex_outer : ∃ w₁ : Fin 11, w₁.val < 5 ∧ φ (Sum.inl w₁) = c₃ := by
    by_contra! hall
    have htwo : ∀ x y z : Fin 3, x ≠ c₃ → y ≠ c₃ → z ≠ c₃ → x ≠ y → y ≠ z → x = z := by
      intro x y z; fin_cases c₃ <;> fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
    have h02 := htwo _ _ _ (hall 0 (by decide)) (hall 1 (by decide)) (hall 2 (by decide))
      (hadj_del 0 1 (by decide) (by decide)) (hadj_del 1 2 (by decide) (by decide))
    have h24 := htwo _ _ _ (hall 2 (by decide)) (hall 3 (by decide)) (hall 4 (by decide))
      (hadj_del 2 3 (by decide) (by decide)) (hadj_del 3 4 (by decide) (by decide))
    exact hadj_del 4 0 (by decide) (by decide) (h02.trans h24).symm
  obtain ⟨w₁, hw₁_lt, hw₁_c3⟩ := hex_outer
  have hex_inner : ∃ w₂ : Fin 11, 5 ≤ w₂.val ∧ φ (Sum.inl w₂) = c₃ := by
    by_cases h9 : φ (Sum.inl 9) = cc
    · exact ⟨10, by decide, huniq _ (hadj_del 6 10 (by decide) (by decide)).symm
        fun h10 ↦ hadj_del 9 10 (by decide) (by decide) (h9.trans h10.symm)⟩
    · exact ⟨9, by decide, huniq _ (fun h ↦
        hadj_del 0 9 (by decide) (by decide) (h06_eq.trans h.symm)) h9⟩
  obtain ⟨w₂, hw₂_ge, hw₂_c3⟩ := hex_inner
  have hw_ne : w₁ ≠ w₂ := fun h ↦ by have := congrArg Fin.val h; omega
  let S : Finset (Fin 11 ⊕ Option (Fin t)) := insert (Sum.inl w₁) (insert (Sum.inl w₂)
    (Finset.univ.image (fun j : Fin t ↦ (Sum.inr (some j) : Fin 11 ⊕ Option (Fin t)))))
  have hS_card : S.card = t + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hw_ne]), Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun _ _ h ↦ Option.some.inj (Sum.inr.inj h)),
      Finset.card_fin]
  have hle : t + 2 ≤ (colorClass φ c₃).ncard := by
    rw [← hS_card, ← Set.ncard_coe_finset]; refine Set.ncard_le_ncard fun x hx ↦ ?_
    simp only [S, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_insert_iff, Set.mem_range] at hx
    rcases hx with rfl | rfl | ⟨j, rfl⟩; exacts [hw₁_c3, hw₂_c3, hpart j]
  exact ⟨c₃, hle, by rw [hcard]; omega⟩

/-- Positive witness for `IsChromaticCritical`: $K_4$ on `Fin 4` is $4$-chromatic-critical. -/
theorem isChromaticCritical_completeGraph_fin4 : IsChromaticCritical (completeGraph (Fin 4)) 4 := by
  refine isChromaticCritical_succ_of_forall_deleteEdges ?_
    (fun v ↦ ⟨if v = 0 then 1 else 0, by fin_cases v <;> decide⟩) ?_
  · rintro ⟨c⟩
    have hle := Fintype.card_le_of_injective c fun x y h ↦ by by_contra hne; exact c.valid hne h
    simp only [Fintype.card_fin] at hle; omega
  · intro u v huv
    let e : {x : Fin 4 // x ≠ v} ≃ Fin 3 := Fintype.equivFinOfCardEq (by fin_cases v <;> decide)
    refine ⟨Coloring.mk (fun x : Fin 4 ↦ if hx : x = v then e ⟨u, huv⟩ else e ⟨x, hx⟩)
      fun {x y} hxy ↦ ?_⟩
    obtain ⟨hxy_ne, hne_edge⟩ := (completeGraph (Fin 4)).deleteEdges_adj.mp hxy
    by_cases hx : x = v <;> by_cases hy : y = v <;> simp only [hx, hy, ↓reduceDIte]
    · exact (hxy_ne (hx.trans hy.symm)).elim
    · intro hEq
      have huy : u = y := congrArg Subtype.val (e.injective hEq)
      exact hne_edge (by rw [hx, ← huy, Sym2.eq_swap]; rfl)
    · intro hEq
      have hxu : x = u := congrArg Subtype.val (e.injective hEq)
      exact hne_edge (by rw [hxu, hy]; rfl)
    · intro hEq; exact hxy_ne (congrArg Subtype.val (e.injective hEq))

/-- Negative witness for `IsChromaticCritical`: $K_4 \oplus \bot_{\mathrm{Unit}}$ is not
$4$-chromatic-critical because deleting the isolated vertex leaves a non-$3$-colorable subgraph. -/
theorem not_isChromaticCritical_sum_isolated :
    ¬ IsChromaticCritical ((completeGraph (Fin 4)) ⊕g (⊥ : SimpleGraph Unit)) 4 := by
  intro hcrit
  let G : SimpleGraph (Fin 4 ⊕ Unit) := (completeGraph (Fin 4)) ⊕g (⊥ : SimpleGraph Unit)
  let H' : G.Subgraph :=
    { verts := Set.range Sum.inl, Adj := G.Adj, adj_sub := fun h ↦ h, symm := G.symm,
      edge_vert := fun {x y} h ↦ by
        rcases x with i | u <;> rcases y with j | v
        exacts [⟨i, rfl⟩, (not_adj_sum_inl_inr i v h).elim,
          (not_adj_sum_inl_inr j u h.symm).elim, (sum_adj_inr.mp h).elim] }
  have hlt : H' < ⊤ := lt_of_le_of_ne le_top fun htop ↦ by
    have hmem : (Sum.inr () : Fin 4 ⊕ Unit) ∈ H'.verts := by rw [htop, Subgraph.verts_top]; trivial
    rcases hmem with ⟨_, hi⟩; nomatch hi
  obtain ⟨ψ⟩ := (isChromaticCritical_succ_iff_colorable.mp hcrit).2 H' hlt
  exact (isChromaticCritical_succ_iff_colorable.mp isChromaticCritical_completeGraph_fin4).1
    ⟨Coloring.mk (fun i : Fin 4 ↦ ψ ⟨Sum.inl i, ⟨i, rfl⟩⟩) fun hij ↦
      ψ.valid (show G.Adj (Sum.inl _) (Sum.inl _) from
        (sum_adj_inl (G := completeGraph (Fin 4)) (H := (⊥ : SimpleGraph Unit))).mpr hij)⟩

/-- **Large-$k$ independent-set peeling reduction**: peel an independent set $S$ of size $B$ from
the largest color class ($> B$) and extend any balanced $k$-coloring of $G[V \setminus S]$. -/
theorem exists_balanced_coloring_succ_of_peel {V : Type*} [Finite V] {k : ℕ}
    {G : SimpleGraph V} (φ : G.Coloring (Fin (k + 1))) (B : ℕ) (hgt : B < maxColorClassCard φ) :
    ∃ S : Set V, G.IsIndepSet S ∧ S.ncard = B ∧
      ∀ ψ : (G.induce Sᶜ).Coloring (Fin k), (∀ c : Fin k, (colorClass ψ c).ncard ≤ B) →
        ∃ φ' : G.Coloring (Fin (k + 1)), ∀ c : Fin (k + 1), (colorClass φ' c).ncard ≤ B := by
  classical
  cases nonempty_fintype V
  have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
  let c₀ := mostFrequentColor hk1 φ
  have hc₀_card : (colorClass φ c₀).ncard = maxColorClassCard φ :=
    ncard_colorClass_mostFrequentColor hk1 φ
  obtain ⟨S, hS_sub, hS_card⟩ := Set.exists_subset_card_eq (by omega : B ≤ (colorClass φ c₀).ncard)
  refine ⟨S, (isIndepSet_colorClass φ c₀).mono hS_sub, hS_card, fun ψ hψ ↦ ?_⟩
  let φ' : G.Coloring (Fin (k + 1)) := Coloring.mk
    (fun v ↦ if hv : v ∈ S then Fin.last k else (ψ ⟨v, hv⟩).castSucc) fun {u v} hadj ↦ by
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp only [hu, hv, ↓reduceDIte]
      exacts [((isIndepSet_colorClass φ c₀).mono hS_sub hu hv (G.ne_of_adj hadj) hadj).elim,
        (Fin.castSucc_lt_last (ψ ⟨v, hv⟩)).ne.symm, (Fin.castSucc_lt_last (ψ ⟨u, hu⟩)).ne,
        Fin.castSucc_injective k |>.ne (ψ.valid hadj)]
  have hφ' : ∀ v, φ' v = if hv : v ∈ S then Fin.last k else (ψ ⟨v, hv⟩).castSucc := fun _ ↦ rfl
  refine ⟨φ', fun c ↦ ?_⟩
  induction c using Fin.lastCases with
  | last =>
    have hlast : colorClass φ' (Fin.last k) = S := by
      ext v; simp only [mem_colorClass_iff, hφ']; split_ifs with hv
      · exact ⟨fun _ ↦ hv, fun _ ↦ rfl⟩
      · exact ⟨fun h ↦ ((Fin.castSucc_lt_last (ψ ⟨v, hv⟩)).ne h).elim, fun h ↦ (hv h).elim⟩
    rw [hlast, hS_card]
  | cast i =>
    have himg : colorClass φ' i.castSucc = Subtype.val '' colorClass ψ i := by
      ext v; simp only [mem_colorClass_iff, hφ', Set.mem_image, Subtype.exists, Set.mem_compl_iff]
      split_ifs with hv
      · refine ⟨fun h ↦ ((Fin.castSucc_lt_last i).ne h.symm).elim, ?_⟩
        rintro ⟨_, hnotS, _, rfl⟩; exact (hnotS hv).elim
      · exact ⟨fun h ↦ ⟨v, hv, Fin.castSucc_injective k h, rfl⟩,
          fun ⟨_, _, hEq, rfl⟩ ↦ congrArg Fin.castSucc hEq⟩
    rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective]; exact hψ i

/-- **Conjecture 21** (`\label{conj:grotzsch}`): every triangle-free planar graph on $n \ge 2$
vertices admits a $3$-coloring with each color class of size at most $n / 2$. -/
def BalancedGrotzschConjecture : Prop :=
  ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
    G.IsWagnerPlanar → G.CliqueFree 3 → 2 ≤ Nat.card V →
      ∃ φ : G.Coloring (Fin 3), ∀ c : Fin 3, 2 * (colorClass φ c).ncard ≤ Nat.card V
/-- Definitional expansion of `BalancedGrotzschConjecture`. -/
theorem balancedGrotzschConjecture_def :
    BalancedGrotzschConjecture = (∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
      G.IsWagnerPlanar → G.CliqueFree 3 → 2 ≤ Nat.card V →
        ∃ φ : G.Coloring (Fin 3), ∀ c : Fin 3, 2 * (colorClass φ c).ncard ≤ Nat.card V) := by rfl
@[simp, grind =] theorem balancedGrotzschConjecture_iff :
    BalancedGrotzschConjecture ↔ ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
      G.IsWagnerPlanar → G.CliqueFree 3 → 2 ≤ Nat.card V →
        ∃ φ : G.Coloring (Fin 3), ∀ c : Fin 3, 2 * (colorClass φ c).ncard ≤ Nat.card V := by rfl

private lemma cliqueFree_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {n : ℕ} (hG : G.CliqueFree n) : H.CliqueFree n := by
  intro s hs
  refine hG (s.map e.symm.toEquiv.toEmbedding)
    ⟨fun u hu v hv huv ↦ ?_, by rw [Finset.card_map]; exact hs.2⟩
  simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image] at hu hv
  obtain ⟨u', hu', rfl⟩ := hu; obtain ⟨v', hv', rfl⟩ := hv
  exact e.symm.map_rel_iff.mpr (hs.1 hu' hv' fun h ↦ huv (congrArg e.symm h))
private lemma transport_balanced_three_coloring {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (h : ∃ φ : H.Coloring (Fin 3), ∀ c : Fin 3, 2 * (colorClass φ c).ncard ≤ Nat.card W) :
    ∃ φ : G.Coloring (Fin 3), ∀ c : Fin 3, 2 * (colorClass φ c).ncard ≤ Nat.card V := by
  obtain ⟨φ, hφ⟩ := h
  let φ' : G.Coloring (Fin 3) :=
    Coloring.mk (fun v ↦ φ (e v)) fun hadj ↦ φ.valid (e.map_rel_iff.mpr hadj)
  refine ⟨φ', fun c ↦ ?_⟩
  have himg : e.toEquiv '' colorClass φ' c = colorClass φ c := by
    ext w; simp only [Set.mem_image, mem_colorClass_iff]
    exact ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ hv,
      fun hw ↦ ⟨e.symm w, by change φ (e (e.symm w)) = c; simpa using hw, e.apply_symm_apply w⟩⟩
  rw [← Set.ncard_image_of_injective (colorClass φ' c) e.toEquiv.injective, himg,
    Nat.card_congr e.toEquiv]; exact hφ c

/-- Universe-polymorphic equivalence of `BalancedGrotzschConjecture`. -/
theorem balancedGrotzschConjecture_iff_univ.{u} :
    BalancedGrotzschConjecture ↔ ∀ ⦃V : Type u⦄ [Finite V] (G : SimpleGraph V),
      G.IsWagnerPlanar → G.CliqueFree 3 → 2 ≤ Nat.card V →
        ∃ φ : G.Coloring (Fin 3), ∀ c : Fin 3, 2 * (colorClass φ c).ncard ≤ Nat.card V := by
  constructor
  · intro h V _ G hP hCF hV
    let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
    let iso : G ≃g G.comap e.symm := { toEquiv := e, map_rel_iff' := fun {a b} ↦ by simp }
    exact transport_balanced_three_coloring iso
      (h _ (iso.isWagnerPlanar_iff.mp hP) (cliqueFree_of_iso iso hCF) (by rwa [Nat.card_fin]))
  · intro h V _ G hP hCF hV
    let e : V ≃ ULift.{u} V := Equiv.ulift.symm
    let iso : G ≃g G.comap Equiv.ulift := { toEquiv := e, map_rel_iff' := fun {a b} ↦ by simp [e] }
    have _ : Finite (ULift.{u} V) := Finite.of_equiv V e
    exact transport_balanced_three_coloring iso
      (h _ (iso.isWagnerPlanar_iff.mp hP) (cliqueFree_of_iso iso hCF)
        (by rwa [← Nat.card_congr e]))

end Papers.arxiv_2607_13025

end
