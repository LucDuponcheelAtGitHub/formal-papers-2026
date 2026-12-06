module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Leproult, Maria Eulália Vares,
   "Critical oriented percolation enhanced along random supercritical horizontal lines",
   arXiv:2610.18312, https://arxiv.org/abs/2610.18312. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18312.RenormLattice

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Ladder Path Splicing and Deterministic Path Reconstruction from the Renormalized Lattice

Deterministic geometric path reconstruction transferring crossings and infinite open oriented paths
from the multi-scale renormalized lattice $\mathbb{V}$ back to the underlying even space-time
lattice $\widetilde{\mathbb{Z}}^2_+$, formalized in Lean with standard axioms:

1. **Integer-height parallelogram crossings and discrete first-hit lemmas**: equivalence between
   `vertCrossEvent` on any integer-height parallelogram box of horizontal width at least $2$ and
   height-parameterized open paths `IsOpenPathInOn`, together with discrete $\pm 1$-step upward and
   downward intermediate-value hitting lemmas.
2. **Ladder climbing and corridor crossings**: for every odd parameter $N = 2k + 1 \ge 3$ and base
   point $z \in \mathbb{R} \times [0, \infty)$, the ladder event $\mathrm{Lad}(\Lambda_N(z))$
   produces an open oriented path inside $\Lambda_N(z)$ from height $\lceil z_2 \rceil_+$ to height
   $\lceil z_2 \rceil_+ + 6LN - 1$, and hence a vertical crossing of the ambient $3w \times 6LN$
   rectangular corridor box.
3. **Coherent reconstruction of an infinite open path**: for every slab-selection sequence
   $(X_k)_{k \ge 0}$ with infinitely many retained slabs, every infinite open oriented path on
   $\mathbb{V}$ starting at floor $0$ induces, via an inductive `Nat.rec` family of stabilizing
   finite open paths satisfying the arrival-interval invariant $S^{d_{n-1}}_{i_n, n}$ at each floor
   bottom $h_n$, an infinite height-parameterized open oriented path on $\widetilde{\mathbb{Z}}^2_+$
   starting at height $\tilde h_0$, and consequently an infinite forward cluster
   `orientedSiteCluster`.

## Main declarations

- `Papers.arxiv_2610_18312.mem_vertCrossEvent_parallelogramBox_iff`: equivalence between
  `vertCrossEvent` and `IsOpenPathInOn` for integer-height parallelogram boxes of width $\ge 2$.
- `Papers.arxiv_2610_18312.exists_isOpenPathInOn_of_mem_ladderEvent`: open oriented path inside
  $\Lambda_{2k+1}(z)$ spanning $[\lceil z_2 \rceil_+, \lceil z_2 \rceil_+ + 6L(2k + 1) - 1]$ on
  `ladderEvent`.
- `Papers.arxiv_2610_18312.mem_vertCrossEvent_rectBox_of_mem_ladderEvent`,
  `Papers.arxiv_2610_18312.ladderEvent_subset_vertCrossEvent_rectBox`: vertical crossing of
  $z + R((3w, 0), (0, 6L(2k + 1)))$ induced by `ladderEvent`.
- `Papers.arxiv_2610_18312.exists_isOpenPathInOn_and_vertCrossEvent_of_odd`: odd-$N$ formulation
  for $N \ge 3$ odd.
- `Papers.arxiv_2610_18312.exists_isOpenPathInOn_corridorBox_of_mem_renormVertexOpen`: corridor
  open path across $[h_n, \tilde h_n + 6L - 1]$ at an open vertex with $\kappa_n \ge 1$.
- `Papers.arxiv_2610_18312.exists_isInfiniteOpenPathFrom_of_hasInfiniteRenormOpenPath_beta`,
  `Papers.arxiv_2610_18312.exists_infinite_orientedSiteCluster_of_hasInfiniteRenormOpenPath_beta`,
  `Papers.arxiv_2610_18312.exists_isInfiniteOpenPathFrom_of_hasInfiniteRenormOpenPath`,
  `Papers.arxiv_2610_18312.exists_infinite_orientedSiteCluster_of_hasInfiniteRenormOpenPath`,
  `Papers.arxiv_2610_18312.exists_infinite_cluster_of_hasInfiniteRenormOpenPath_origin`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.18312`):
- `\label{sec:renormZe}`, `\label{lem:ladderpath}` (lines 1277–1337):
  `exists_isOpenPathInOn_of_mem_ladderEvent`, `mem_vertCrossEvent_rectBox_of_mem_ladderEvent`,
  `ladderEvent_subset_vertCrossEvent_rectBox`,
  `exists_isOpenPathInOn_and_vertCrossEvent_of_odd`,
  `exists_isOpenPathInOn_corridorBox_of_mem_renormVertexOpen`.
- `\label{prop:reconstruction}`, `\label{eq:induction}`, `\label{fig:pathgoodvertex}`,
  `\label{fig:pathbadvertex}` (lines 1268–1272, 1339–1515):
  `exists_isInfiniteOpenPathFrom_of_hasInfiniteRenormOpenPath_beta`,
  `exists_infinite_orientedSiteCluster_of_hasInfiniteRenormOpenPath_beta`,
  `exists_isInfiniteOpenPathFrom_of_hasInfiniteRenormOpenPath`,
  `exists_infinite_orientedSiteCluster_of_hasInfiniteRenormOpenPath`,
  `exists_infinite_cluster_of_hasInfiniteRenormOpenPath_origin`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_18312

open ProbabilityTheory

/-! ### Section 1: Parallelogram Crossings and Discrete First-Hit Splicing Helpers -/

section BoxCrossingsAndHitting

private lemma nat_ceil_add_nat {y : ℝ} (hy : 0 ≤ y) (m : ℕ) :
    ⌈y + (m : ℝ)⌉₊ = ⌈y⌉₊ + m := by
  have hle : ⌈y + (m : ℝ)⌉₊ ≤ ⌈y⌉₊ + m := by
    refine Nat.ceil_le.mpr ?_
    push_cast
    linarith [Nat.le_ceil y]
  have hlt : ⌈y⌉₊ + m < ⌈y + (m : ℝ)⌉₊ + 1 := by
    have h1 : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hy
    have h2 : y + (m : ℝ) ≤ (⌈y + (m : ℝ)⌉₊ : ℝ) := Nat.le_ceil (y + (m : ℝ))
    have hcast : ((⌈y⌉₊ + m : ℕ) : ℝ) < ((⌈y + (m : ℝ)⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    exact Nat.cast_lt.mp hcast
  omega

private lemma exists_mem_Ico_real_eq_iff {x₀ a x : ℝ} (ha : 0 < a) :
    (∃ s ∈ Set.Ico (0 : ℝ) 1, x = x₀ + s * a) ↔ x₀ ≤ x ∧ x < x₀ + a := by
  refine ⟨fun ⟨s, ⟨hs0, hs1⟩, hx⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  refine ⟨(x - x₀) / a, ⟨div_nonneg (by linarith) ha.le, (div_lt_one ha).mpr (by linarith)⟩, ?_⟩
  rw [div_mul_cancel₀ _ ha.ne', add_sub_cancel]

private lemma mem_rectBox_iff {z : ℝ × ℝ} (hz : 0 ≤ z.2) {a : ℝ} (ha : 0 < a) {c : ℕ}
    (hc : 1 ≤ c) {u : EvenLatticeSite} :
    u ∈ parallelogramBox z (a, 0) (0, (c : ℝ)) ↔
      z.1 ≤ (u.1.1 : ℝ) ∧ (u.1.1 : ℝ) < z.1 + a ∧
        ⌈z.2⌉₊ ≤ u.1.2 ∧ u.1.2 ≤ ⌈z.2⌉₊ + c - 1 := by
  rw [mem_parallelogramBox_iff]
  refine ⟨fun ⟨s, hs, t, ht, hu1, hu2⟩ ↦ ?_, fun ⟨hx1, hx2, ht1, ht2⟩ ↦ ?_⟩
  · simp only [mul_zero, add_zero] at hu1
    have hx := (exists_mem_Ico_real_eq_iff ha).mp ⟨s, hs, hu1⟩
    have hy := (exists_mem_Ico_natCast_eq_iff hz hc u.1.2).mp ⟨t, ht, hu2⟩
    exact ⟨hx.1, hx.2, hy.1, hy.2⟩
  · obtain ⟨s, hs, hu1⟩ := (exists_mem_Ico_real_eq_iff ha).mpr ⟨hx1, hx2⟩
    obtain ⟨t, ht, hu2⟩ := (exists_mem_Ico_natCast_eq_iff hz hc u.1.2).mpr ⟨ht1, ht2⟩
    exact ⟨s, hs, t, ht, by simp [hu1], hu2⟩

/-- Vertical crossing of an integer-height parallelogram box `parallelogramBox z (a, 0) (b, c)`
with $z_2 \ge 0$, horizontal width $a \ge 2$, and height $c \ge 1$ is equivalent to the existence
of a height-parameterized open path `IsOpenPathInOn` spanning
$[\lceil z_2 \rceil_+, \lceil z_2 \rceil_+ + c - 1]$. -/
theorem mem_vertCrossEvent_parallelogramBox_iff {z : ℝ × ℝ} (hz : 0 ≤ z.2) {a b : ℝ}
    (ha : 2 ≤ a) {c : ℕ} (hc : 1 ≤ c) {η : EvenLatticeSite → Bool} :
    η ∈ vertCrossEvent (parallelogramBox z (a, 0) (b, (c : ℝ))) ↔
      ∃ γ : ℕ → ℤ, IsOpenPathInOn η (parallelogramBox z (a, 0) (b, (c : ℝ)))
        ⌈z.2⌉₊ (⌈z.2⌉₊ + c - 1) γ := by
  let R := parallelogramBox z (a, 0) (b, (c : ℝ))
  have himg := image_snd_parallelogramBox_int_height hz (b := b) ha hc
  have hbot_ex : ∃ w ∈ R, w.1.2 = ⌈z.2⌉₊ := by
    have hm : ⌈z.2⌉₊ ∈ {h : ℕ | ⌈z.2⌉₊ ≤ h ∧ h ≤ ⌈z.2⌉₊ + c - 1} := ⟨le_rfl, by omega⟩
    rw [← himg] at hm; exact hm
  have htop_ex : ∃ w ∈ R, w.1.2 = ⌈z.2⌉₊ + c - 1 := by
    have hm : ⌈z.2⌉₊ + c - 1 ∈ {h : ℕ | ⌈z.2⌉₊ ≤ h ∧ h ≤ ⌈z.2⌉₊ + c - 1} := ⟨by omega, le_rfl⟩
    rw [← himg] at hm; exact hm
  rw [mem_vertCrossEvent_iff]
  refine ⟨fun ⟨u₀, hu₀, u₁, hu₁, hp⟩ ↦ ?_, fun ⟨γ, hγ⟩ ↦ ?_⟩
  · obtain ⟨w₀, hw₀R, hw₀2⟩ := hbot_ex
    obtain ⟨w₁, hw₁R, hw₁2⟩ := htop_ex
    have hu₀_eq : u₀.1.2 = ⌈z.2⌉₊ := le_antisymm
      (hw₀2 ▸ hu₀.2 w₀ hw₀R)
      (snd_mem_Icc_of_mem_parallelogramBox_int_height hz hc hu₀.1).1
    have hu₁_eq : u₁.1.2 = ⌈z.2⌉₊ + c - 1 := le_antisymm
      (snd_mem_Icc_of_mem_parallelogramBox_int_height hz hc hu₁.1).2
      (hw₁2 ▸ hu₁.2 w₁ hw₁R)
    obtain ⟨γ, hγ, _, _⟩ := hasOrientedSitePathIn_iff_exists_isOpenPathInOn.mp hp
    rw [hu₀_eq, hu₁_eq] at hγ
    exact ⟨γ, hγ⟩
  · let h₀ := ⌈z.2⌉₊
    let h₁ := ⌈z.2⌉₊ + c - 1
    have hh₀₁ : h₀ ≤ h₁ := by omega
    have hev₀ : Even (γ h₀ + (h₀ : ℤ)) := hγ.1.2.1 h₀ ⟨le_rfl, hh₀₁⟩
    have hev₁ : Even (γ h₁ + (h₁ : ℤ)) := hγ.1.2.1 h₁ ⟨hh₀₁, le_rfl⟩
    let u₀ : EvenLatticeSite := ⟨(γ h₀, h₀), hev₀⟩
    let u₁ : EvenLatticeSite := ⟨(γ h₁, h₁), hev₁⟩
    refine ⟨u₀, ⟨hγ.2 h₀ ⟨le_rfl, hh₀₁⟩ hev₀, fun w' hw' ↦
        (snd_mem_Icc_of_mem_parallelogramBox_int_height hz hc hw').1⟩,
      u₁, ⟨hγ.2 h₁ ⟨hh₀₁, le_rfl⟩ hev₁, fun w' hw' ↦
        (snd_mem_Icc_of_mem_parallelogramBox_int_height hz hc hw').2⟩,
      hasOrientedSitePathIn_iff_exists_isOpenPathInOn.mpr ⟨γ, hγ, rfl, rfl⟩⟩

private lemma first_hit_up {η : EvenLatticeSite → Bool} {a b : ℕ} {σ : ℕ → ℤ}
    (hσ : IsOpenPathOn η a b σ) {M : ℤ} (ha : σ a < M) (hb : M ≤ σ b) :
    ∃ s ∈ Set.Ioc a b, σ s = M ∧ ∀ l, a ≤ l → l < s → σ l < M := by
  have hab : a ≤ b := hσ.1
  let S : Set ℕ := {l : ℕ | a ≤ l ∧ l ≤ b ∧ M ≤ σ l}
  have hbS : b ∈ S := ⟨hab, le_rfl, hb⟩
  let s := sInf S
  have hs_mem : s ∈ S := Nat.sInf_mem ⟨b, hbS⟩
  have hsa : a < s := lt_of_le_of_ne hs_mem.1 fun heq ↦ by
    rw [← heq] at hs_mem; linarith [hs_mem.2.2]
  have hbelow : ∀ l, a ≤ l → l < s → σ l < M := by
    intro l hal hls
    by_contra hge; push Not at hge
    have hlS : l ∈ S := ⟨hal, hls.le.trans hs_mem.2.1, hge⟩
    exact absurd (Nat.sInf_le hlS) (by omega)
  have hprev_lt : σ (s - 1) < M := hbelow (s - 1) (by omega) (by omega)
  have hstep : σ s = σ (s - 1) + 1 ∨ σ s = σ (s - 1) - 1 := by
    have hs1 := hσ.2.2.1 (s - 1) (by omega) (lt_of_lt_of_le (by omega : s - 1 < s) hs_mem.2.1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ s)] at hs1
  have hs_eq : σ s = M := by
    have hge := hs_mem.2.2
    rcases hstep with h1 | h1 <;> omega
  exact ⟨s, ⟨hsa, hs_mem.2.1⟩, hs_eq, hbelow⟩

private lemma first_hit_down {η : EvenLatticeSite → Bool} {a b : ℕ} {σ : ℕ → ℤ}
    (hσ : IsOpenPathOn η a b σ) {M : ℤ} (ha : M < σ a) (hb : σ b ≤ M) :
    ∃ s ∈ Set.Ioc a b, σ s = M ∧ ∀ l, a ≤ l → l < s → M < σ l := by
  have hab : a ≤ b := hσ.1
  let S : Set ℕ := {l : ℕ | a ≤ l ∧ l ≤ b ∧ σ l ≤ M}
  have hbS : b ∈ S := ⟨hab, le_rfl, hb⟩
  let s := sInf S
  have hs_mem : s ∈ S := Nat.sInf_mem ⟨b, hbS⟩
  have hsa : a < s := lt_of_le_of_ne hs_mem.1 fun heq ↦ by
    rw [← heq] at hs_mem; linarith [hs_mem.2.2]
  have habove : ∀ l, a ≤ l → l < s → M < σ l := by
    intro l hal hls
    by_contra hle; push Not at hle
    have hlS : l ∈ S := ⟨hal, hls.le.trans hs_mem.2.1, hle⟩
    exact absurd (Nat.sInf_le hlS) (by omega)
  have hprev_gt : M < σ (s - 1) := habove (s - 1) (by omega) (by omega)
  have hstep : σ s = σ (s - 1) + 1 ∨ σ s = σ (s - 1) - 1 := by
    have hs1 := hσ.2.2.1 (s - 1) (by omega) (lt_of_lt_of_le (by omega : s - 1 < s) hs_mem.2.1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ s)] at hs1
  have hs_eq : σ s = M := by
    have hle := hs_mem.2.2
    rcases hstep with h1 | h1 <;> omega
  exact ⟨s, ⟨hsa, hs_mem.2.1⟩, hs_eq, habove⟩

private lemma splice_isOpenPathOn_at_eq {η : EvenLatticeSite → Bool}
    {a₀ a₁ b₀ b₁ s₀ : ℕ} {γ₁ γ₂ : ℕ → ℤ}
    (hγ₁ : IsOpenPathOn η a₀ a₁ γ₁) (hγ₂ : IsOpenPathOn η b₀ b₁ γ₂)
    (ha₀ : a₀ ≤ s₀) (ha₁ : s₀ ≤ a₁) (hb₀ : b₀ ≤ s₀) (hb₁ : s₀ ≤ b₁)
    (heq : γ₁ s₀ = γ₂ s₀) :
    IsOpenPathOn η a₀ b₁ (fun l ↦ if l ≤ s₀ then γ₁ l else γ₂ l) := by
  obtain ⟨hs_ge, hs_le, _, hsp, _⟩ :=
    planar_crossing_eq_and_splice hγ₁ hγ₂ ha₀ le_rfl ha₁ hb₀ hb₁ heq.le heq.symm.le
  rwa [le_antisymm hs_le hs_ge] at hsp

end BoxCrossingsAndHitting

/-! ### Section 2: Ladder Climbing and Corridor Crossings -/

section LadderPath

private lemma ladderRail_subset_ladderSet {L : ℕ} {w : ℤ} {k : ℕ} {z : ℝ × ℝ} {j : ℕ}
    (hj : j < k) :
    ladderRail L w z j ⊆ ladderSet L w k z := by
  intro u hu
  rw [ladderSet_def]
  exact .inl (Set.mem_iUnion₂.mpr ⟨j, hj, hu⟩)

private lemma ladderRung_subset_ladderSet {L : ℕ} {w : ℤ} {k : ℕ} {z : ℝ × ℝ} {j : ℕ}
    (hj : j < k - 1) :
    ladderRung L w z j ⊆ ladderSet L w k z := by
  intro u hu
  rw [ladderSet_def]
  exact .inr (Set.mem_iUnion₂.mpr ⟨j, hj, hu⟩)

private lemma mem_ladderRail_iff {L : ℕ} (hL : 1 ≤ L) {w : ℤ} (hw : 2 ≤ w) {z : ℝ × ℝ}
    (hz : 0 ≤ z.2) (j : ℕ) {u : EvenLatticeSite} :
    u ∈ ladderRail L w z j ↔
      z.1 + (if Odd j then 2 * (w : ℝ) else 0) ≤ (u.1.1 : ℝ) ∧
        (u.1.1 : ℝ) < z.1 + (if Odd j then 2 * (w : ℝ) else 0) + (w : ℝ) ∧
        ⌈z.2⌉₊ + 12 * L * j ≤ u.1.2 ∧ u.1.2 ≤ ⌈z.2⌉₊ + 12 * L * j + 18 * L - 1 := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
  have hz_j : 0 ≤ z.2 + ((12 * L * j : ℕ) : ℝ) := add_nonneg hz (Nat.cast_nonneg _)
  rw [ladderRail_def, mem_rectBox_iff hz_j hw_pos (by omega : 1 ≤ 18 * L),
    nat_ceil_add_nat hz (12 * L * j)]

private lemma mem_ladderRung_iff {L : ℕ} (hL : 1 ≤ L) {w : ℤ} (hw : 2 ≤ w) {z : ℝ × ℝ}
    (hz : 0 ≤ z.2) (j : ℕ) {u : EvenLatticeSite} :
    u ∈ ladderRung L w z j ↔
      z.1 ≤ (u.1.1 : ℝ) ∧ (u.1.1 : ℝ) < z.1 + 3 * (w : ℝ) ∧
        ⌈z.2⌉₊ + 12 * L * (j + 1) ≤ u.1.2 ∧
        u.1.2 ≤ ⌈z.2⌉₊ + 12 * L * (j + 1) + 6 * L - 1 := by
  have hw3_pos : (0 : ℝ) < 3 * (w : ℝ) := by
    have : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
    linarith
  have hz_j : 0 ≤ z.2 + ((12 * L * (j + 1) : ℕ) : ℝ) := add_nonneg hz (Nat.cast_nonneg _)
  rw [ladderRung_def, mem_rectBox_iff hz_j hw3_pos (by omega : 1 ≤ 6 * L),
    nat_ceil_add_nat hz (12 * L * (j + 1))]

private lemma rail_mem_rung_of_ge {L : ℕ} (hL : 1 ≤ L) {w : ℤ} (hw : 2 ≤ w) {z : ℝ × ℝ}
    (hz : 0 ≤ z.2) {j : ℕ} {u : EvenLatticeSite}
    (hu : u ∈ ladderRail L w z j) (hge : ⌈z.2⌉₊ + 12 * L * (j + 1) ≤ u.1.2) :
    u ∈ ladderRung L w z j := by
  rw [mem_ladderRail_iff hL hw hz j] at hu
  rw [mem_ladderRung_iff hL hw hz j]
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
  have hmul1 : 12 * L * (j + 1) = 12 * L * j + 12 * L := by ring
  obtain ⟨hx1, hx2, _, ht2⟩ := hu
  refine ⟨?_, ?_, hge, by omega⟩
  · split_ifs at hx1 <;> linarith
  · split_ifs at hx2 <;> linarith

private lemma next_rail_mem_rung_of_le {L : ℕ} (hL : 1 ≤ L) {w : ℤ} (hw : 2 ≤ w) {z : ℝ × ℝ}
    (hz : 0 ≤ z.2) {j : ℕ} {u : EvenLatticeSite}
    (hu : u ∈ ladderRail L w z (j + 1))
    (hle : u.1.2 ≤ ⌈z.2⌉₊ + 12 * L * (j + 1) + 6 * L - 1) :
    u ∈ ladderRung L w z j := by
  rw [mem_ladderRail_iff hL hw hz (j + 1)] at hu
  rw [mem_ladderRung_iff hL hw hz j]
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
  obtain ⟨hx1, hx2, ht1, _⟩ := hu
  refine ⟨?_, ?_, ht1, hle⟩
  · split_ifs at hx1 <;> linarith
  · split_ifs at hx2 <;> linarith

private lemma rail_even_lt_ceil {L : ℕ} (hL : 1 ≤ L) {w : ℤ} (hw : 2 ≤ w) {z : ℝ × ℝ}
    (hz : 0 ≤ z.2) {j : ℕ} (hev : Even j) {u : EvenLatticeSite}
    (hu : u ∈ ladderRail L w z j) :
    u.1.1 < ⌈z.1 + (w : ℝ)⌉ := by
  rw [mem_ladderRail_iff hL hw hz j] at hu
  have hnot : ¬ Odd j := Nat.not_odd_iff_even.mpr hev
  have hx2 := hu.2.1
  simp only [hnot, ↓reduceIte, add_zero] at hx2
  exact Int.cast_lt.mp (hx2.trans_le (Int.le_ceil (z.1 + (w : ℝ))))

private lemma ceil_add_le_rail_odd {L : ℕ} (hL : 1 ≤ L) {w : ℤ} (hw : 2 ≤ w) {z : ℝ × ℝ}
    (hz : 0 ≤ z.2) {j : ℕ} (hodd : Odd j) {u : EvenLatticeSite}
    (hu : u ∈ ladderRail L w z j) :
    ⌈z.1 + (w : ℝ)⌉ + w ≤ u.1.1 := by
  rw [mem_ladderRail_iff hL hw hz j] at hu
  have hx1 := hu.1
  simp only [hodd, ↓reduceIte] at hx1
  have hceil : (⌈z.1 + (w : ℝ)⌉ : ℝ) < z.1 + (w : ℝ) + 1 := Int.ceil_lt_add_one (z.1 + (w : ℝ))
  have hlt : ((⌈z.1 + (w : ℝ)⌉ + w - 1 : ℤ) : ℝ) < (u.1.1 : ℝ) := by push_cast; linarith
  have hilt : ⌈z.1 + (w : ℝ)⌉ + w - 1 < u.1.1 := Int.cast_lt.mp hlt
  omega

private lemma ladder_step_splice_even {L : ℕ} (hL : 1 ≤ L) {w : ℤ} (hw : 2 ≤ w) {k : ℕ}
    {z : ℝ × ℝ} (hz : 0 ≤ z.2) {η : EvenLatticeSite → Bool}
    {j : ℕ} (hj : j + 1 < k) (hev : Even j)
    {Γ_cur γ_cur γ_next : ℕ → ℤ}
    (hΓ_cur : IsOpenPathInOn η (ladderSet L w k z)
      ⌈z.2⌉₊ (⌈z.2⌉₊ + 12 * L * j + 18 * L - 1) Γ_cur)
    (hγ_cur : IsOpenPathInOn η (ladderRail L w z j)
      (⌈z.2⌉₊ + 12 * L * j) (⌈z.2⌉₊ + 12 * L * j + 18 * L - 1) γ_cur)
    (hagree : ∀ l, ⌈z.2⌉₊ + 12 * L * (j + 1) ≤ l → Γ_cur l = γ_cur l)
    (hγ_next : IsOpenPathInOn η (ladderRail L w z (j + 1))
      (⌈z.2⌉₊ + 12 * L * (j + 1)) (⌈z.2⌉₊ + 12 * L * (j + 1) + 18 * L - 1) γ_next)
    (hW : η ∈ rightCrossEvent (ladderRung L w z j)) :
    ∃ Γ_next : ℕ → ℤ,
      IsOpenPathInOn η (ladderSet L w k z)
        ⌈z.2⌉₊ (⌈z.2⌉₊ + 12 * L * (j + 1) + 18 * L - 1) Γ_next ∧
      (∀ l, ⌈z.2⌉₊ + 12 * L * (j + 2) ≤ l → Γ_next l = γ_next l) := by
  have hmul1 : 12 * L * (j + 1) = 12 * L * j + 12 * L := by ring
  have hmul2 : 12 * L * (j + 2) = 12 * L * (j + 1) + 12 * L := by ring
  let m₁ : ℤ := ⌈z.1 + (w : ℝ)⌉
  have hL_sub : ladderSet L w k z ∪ ladderSet L w k z = ladderSet L w k z := Set.union_self _
  have hRung_sub : ladderRung L w z j ⊆ ladderSet L w k z := ladderRung_subset_ladderSet (by omega)
  have hRail_sub : ladderRail L w z (j + 1) ⊆ ladderSet L w k z := ladderRail_subset_ladderSet hj
  have hcur_site : ∀ h ∈ Set.Icc (⌈z.2⌉₊ + 12 * L * (j + 1))
      (⌈z.2⌉₊ + 12 * L * (j + 1) + 6 * L - 1),
      ∃ hev_h : Even (γ_cur h + (h : ℤ)),
        (⟨(γ_cur h, h), hev_h⟩ : EvenLatticeSite) ∈ ladderRail L w z j := fun h ⟨hh1, hh2⟩ ↦
    ⟨hγ_cur.1.2.1 h ⟨by omega, by omega⟩, hγ_cur.2 h ⟨by omega, by omega⟩ _⟩
  have hnext_site : ∀ h ∈ Set.Icc (⌈z.2⌉₊ + 12 * L * (j + 1))
      (⌈z.2⌉₊ + 12 * L * (j + 1) + 6 * L - 1),
      ∃ hev_h : Even (γ_next h + (h : ℤ)),
        (⟨(γ_next h, h), hev_h⟩ : EvenLatticeSite) ∈ ladderRail L w z (j + 1) := fun h ⟨hh1, hh2⟩ ↦
    ⟨hγ_next.1.2.1 h ⟨hh1, by omega⟩, hγ_next.2 h ⟨hh1, by omega⟩ _⟩
  rw [mem_rightCrossEvent_iff] at hW
  obtain ⟨u_a, hu_a, u_b, hu_b, hp⟩ := hW
  obtain ⟨σ, hσ_W, hσa, hσb⟩ := hasOrientedSitePathIn_iff_exists_isOpenPathInOn.mp hp
  have ha_lo : ⌈z.2⌉₊ + 12 * L * (j + 1) ≤ u_a.1.2 :=
    ((mem_ladderRung_iff hL hw hz j).mp hu_a.1).2.2.1
  have hb_hi : u_b.1.2 ≤ ⌈z.2⌉₊ + 12 * L * (j + 1) + 6 * L - 1 :=
    ((mem_ladderRung_iff hL hw hz j).mp hu_b.1).2.2.2
  have hab : u_a.1.2 ≤ u_b.1.2 := hσ_W.1.1
  have hσ : IsOpenPathInOn η (ladderSet L w k z) u_a.1.2 u_b.1.2 σ := hσ_W.mono_set hRung_sub
  obtain ⟨hev_ca, hca_rail⟩ := hcur_site u_a.1.2 ⟨ha_lo, hab.trans hb_hi⟩
  obtain ⟨hev_nb, hnb_rail⟩ := hnext_site u_b.1.2 ⟨ha_lo.trans hab, hb_hi⟩
  have hσa_le_cur : σ u_a.1.2 ≤ γ_cur u_a.1.2 := by
    rw [hσa]
    exact hu_a.2 ⟨(γ_cur u_a.1.2, u_a.1.2), hev_ca⟩
      (rail_mem_rung_of_ge hL hw hz hca_rail ha_lo) rfl
  have hnext_le_σb : γ_next u_b.1.2 ≤ σ u_b.1.2 := by
    rw [hσb]
    exact hu_b.2 ⟨(γ_next u_b.1.2, u_b.1.2), hev_nb⟩
      (next_rail_mem_rung_of_le hL hw hz hnb_rail hb_hi) rfl
  have hcur_a_lt : γ_cur u_a.1.2 < m₁ := rail_even_lt_ceil hL hw hz hev hca_rail
  have hodd_succ : Odd (j + 1) := hev.add_one
  have hnext_b_ge : m₁ + w ≤ γ_next u_b.1.2 := ceil_add_le_rail_odd hL hw hz hodd_succ hnb_rail
  obtain ⟨s₁, ⟨has₁, hs₁b⟩, hσs₁, hbelow₁⟩ :=
    first_hit_up hσ.1 (M := m₁) (hσa_le_cur.trans_lt hcur_a_lt) (by omega)
  obtain ⟨s₂, ⟨has₂, hs₂b⟩, hσs₂, _⟩ :=
    first_hit_up hσ.1 (M := m₁ + w) (by omega : σ u_a.1.2 < m₁ + w)
      (hnext_b_ge.trans hnext_le_σb)
  have hs₁_lt_s₂ : s₁ < s₂ := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hlt
    · omega
    · have := hbelow₁ s₂ has₂.le hlt; omega
  obtain ⟨_, hcs₁_rail⟩ := hcur_site s₁ ⟨ha_lo.trans has₁.le, hs₁b.trans hb_hi⟩
  have hcur_s₁_lt : γ_cur s₁ < m₁ := rail_even_lt_ceil hL hw hz hev hcs₁_rail
  have hΓ_a : σ u_a.1.2 ≤ Γ_cur u_a.1.2 := by rwa [hagree u_a.1.2 ha_lo]
  have hΓ_s₁ : Γ_cur s₁ ≤ σ s₁ := by rw [hagree s₁ (ha_lo.trans has₁.le), hσs₁]; omega
  obtain ⟨_, hs_hi, _, _, hmid_raw⟩ :=
    planar_crossing_eq_and_splice_in hσ hΓ_cur le_rfl has₁.le hs₁b
      (by omega) (by omega) hΓ_a hΓ_s₁
  let s := sInf {l : ℕ | u_a.1.2 ≤ l ∧ Γ_cur l ≤ σ l}
  let Γ_mid : ℕ → ℤ := fun l ↦ if l ≤ s then Γ_cur l else σ l
  have hΓ_mid : IsOpenPathInOn η (ladderSet L w k z) ⌈z.2⌉₊ u_b.1.2 Γ_mid := by
    rwa [hL_sub] at hmid_raw
  have hs_le_s₁ : s ≤ s₁ := hs_hi
  have hmid_s₂ : Γ_mid s₂ = σ s₂ := by
    have hnot : ¬ (s₂ ≤ s) := by omega
    simp [Γ_mid, hnot]
  have hmid_b : Γ_mid u_b.1.2 = σ u_b.1.2 := by
    have hnot : ¬ (u_b.1.2 ≤ s) := by omega
    simp [Γ_mid, hnot]
  obtain ⟨_, hns₂_rail⟩ := hnext_site s₂ ⟨ha_lo.trans has₂.le, hs₂b.trans hb_hi⟩
  have hnext_s₂_ge : m₁ + w ≤ γ_next s₂ := ceil_add_le_rail_odd hL hw hz hodd_succ hns₂_rail
  have hlo₂ : Γ_mid s₂ ≤ γ_next s₂ := by rw [hmid_s₂, hσs₂]; exact hnext_s₂_ge
  have hhi₂ : γ_next u_b.1.2 ≤ Γ_mid u_b.1.2 := by rw [hmid_b]; exact hnext_le_σb
  have hγ_next_set : IsOpenPathInOn η (ladderSet L w k z)
      (⌈z.2⌉₊ + 12 * L * (j + 1)) (⌈z.2⌉₊ + 12 * L * (j + 1) + 18 * L - 1) γ_next :=
    hγ_next.mono_set hRail_sub
  obtain ⟨_, hs'_hi, _, hfinal_raw, _⟩ :=
    planar_crossing_eq_and_splice_in hΓ_mid hγ_next_set
      (by omega) hs₂b le_rfl (ha_lo.trans has₂.le) (by omega) hlo₂ hhi₂
  let s' := sInf {l : ℕ | s₂ ≤ l ∧ γ_next l ≤ Γ_mid l}
  have hs'_le_b : s' ≤ u_b.1.2 := hs'_hi
  refine ⟨fun l ↦ if l ≤ s' then Γ_mid l else γ_next l, by rwa [hL_sub] at hfinal_raw,
    fun l hl ↦ ?_⟩
  have hnot : ¬ (l ≤ s') := by omega
  simp [hnot]

private lemma ladder_step_splice_odd {L : ℕ} (hL : 1 ≤ L) {w : ℤ} (hw : 2 ≤ w) {k : ℕ}
    {z : ℝ × ℝ} (hz : 0 ≤ z.2) {η : EvenLatticeSite → Bool}
    {j : ℕ} (hj : j + 1 < k) (hodd_j : Odd j)
    {Γ_cur γ_cur γ_next : ℕ → ℤ}
    (hΓ_cur : IsOpenPathInOn η (ladderSet L w k z)
      ⌈z.2⌉₊ (⌈z.2⌉₊ + 12 * L * j + 18 * L - 1) Γ_cur)
    (hγ_cur : IsOpenPathInOn η (ladderRail L w z j)
      (⌈z.2⌉₊ + 12 * L * j) (⌈z.2⌉₊ + 12 * L * j + 18 * L - 1) γ_cur)
    (hagree : ∀ l, ⌈z.2⌉₊ + 12 * L * (j + 1) ≤ l → Γ_cur l = γ_cur l)
    (hγ_next : IsOpenPathInOn η (ladderRail L w z (j + 1))
      (⌈z.2⌉₊ + 12 * L * (j + 1)) (⌈z.2⌉₊ + 12 * L * (j + 1) + 18 * L - 1) γ_next)
    (hW : η ∈ leftCrossEvent (ladderRung L w z j)) :
    ∃ Γ_next : ℕ → ℤ,
      IsOpenPathInOn η (ladderSet L w k z)
        ⌈z.2⌉₊ (⌈z.2⌉₊ + 12 * L * (j + 1) + 18 * L - 1) Γ_next ∧
      (∀ l, ⌈z.2⌉₊ + 12 * L * (j + 2) ≤ l → Γ_next l = γ_next l) := by
  have hmul1 : 12 * L * (j + 1) = 12 * L * j + 12 * L := by ring
  have hmul2 : 12 * L * (j + 2) = 12 * L * (j + 1) + 12 * L := by ring
  have hev_succ : Even (j + 1) := hodd_j.add_one
  let m₁ : ℤ := ⌈z.1 + (w : ℝ)⌉
  have hL_sub : ladderSet L w k z ∪ ladderSet L w k z = ladderSet L w k z := Set.union_self _
  have hRung_sub : ladderRung L w z j ⊆ ladderSet L w k z := ladderRung_subset_ladderSet (by omega)
  have hRail_sub : ladderRail L w z (j + 1) ⊆ ladderSet L w k z := ladderRail_subset_ladderSet hj
  have hcur_site : ∀ h ∈ Set.Icc (⌈z.2⌉₊ + 12 * L * (j + 1))
      (⌈z.2⌉₊ + 12 * L * (j + 1) + 6 * L - 1),
      ∃ hev_h : Even (γ_cur h + (h : ℤ)),
        (⟨(γ_cur h, h), hev_h⟩ : EvenLatticeSite) ∈ ladderRail L w z j := fun h ⟨hh1, hh2⟩ ↦
    ⟨hγ_cur.1.2.1 h ⟨by omega, by omega⟩, hγ_cur.2 h ⟨by omega, by omega⟩ _⟩
  have hnext_site : ∀ h ∈ Set.Icc (⌈z.2⌉₊ + 12 * L * (j + 1))
      (⌈z.2⌉₊ + 12 * L * (j + 1) + 6 * L - 1),
      ∃ hev_h : Even (γ_next h + (h : ℤ)),
        (⟨(γ_next h, h), hev_h⟩ : EvenLatticeSite) ∈ ladderRail L w z (j + 1) := fun h ⟨hh1, hh2⟩ ↦
    ⟨hγ_next.1.2.1 h ⟨hh1, by omega⟩, hγ_next.2 h ⟨hh1, by omega⟩ _⟩
  rw [mem_leftCrossEvent_iff] at hW
  obtain ⟨u_a, hu_a, u_b, hu_b, hp⟩ := hW
  obtain ⟨σ, hσ_W, hσa, hσb⟩ := hasOrientedSitePathIn_iff_exists_isOpenPathInOn.mp hp
  have ha_lo : ⌈z.2⌉₊ + 12 * L * (j + 1) ≤ u_a.1.2 :=
    ((mem_ladderRung_iff hL hw hz j).mp hu_a.1).2.2.1
  have hb_hi : u_b.1.2 ≤ ⌈z.2⌉₊ + 12 * L * (j + 1) + 6 * L - 1 :=
    ((mem_ladderRung_iff hL hw hz j).mp hu_b.1).2.2.2
  have hab : u_a.1.2 ≤ u_b.1.2 := hσ_W.1.1
  have hσ : IsOpenPathInOn η (ladderSet L w k z) u_a.1.2 u_b.1.2 σ := hσ_W.mono_set hRung_sub
  obtain ⟨hev_ca, hca_rail⟩ := hcur_site u_a.1.2 ⟨ha_lo, hab.trans hb_hi⟩
  obtain ⟨hev_nb, hnb_rail⟩ := hnext_site u_b.1.2 ⟨ha_lo.trans hab, hb_hi⟩
  have hcur_le_σa : γ_cur u_a.1.2 ≤ σ u_a.1.2 := by
    rw [hσa]
    exact hu_a.2 ⟨(γ_cur u_a.1.2, u_a.1.2), hev_ca⟩
      (rail_mem_rung_of_ge hL hw hz hca_rail ha_lo) rfl
  have hσb_le_next : σ u_b.1.2 ≤ γ_next u_b.1.2 := by
    rw [hσb]
    exact hu_b.2 ⟨(γ_next u_b.1.2, u_b.1.2), hev_nb⟩
      (next_rail_mem_rung_of_le hL hw hz hnb_rail hb_hi) rfl
  have hcur_a_ge : m₁ + w ≤ γ_cur u_a.1.2 := ceil_add_le_rail_odd hL hw hz hodd_j hca_rail
  have hnext_b_lt : γ_next u_b.1.2 < m₁ := rail_even_lt_ceil hL hw hz hev_succ hnb_rail
  obtain ⟨s₁, ⟨has₁, hs₁b⟩, hσs₁, habove₁⟩ :=
    first_hit_down hσ.1 (M := m₁ + w - 1) (by omega) (by omega)
  obtain ⟨s₂, ⟨has₂, hs₂b⟩, hσs₂, _⟩ :=
    first_hit_down hσ.1 (M := m₁ - 1) (by omega) (by omega)
  have hs₁_lt_s₂ : s₁ < s₂ := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hlt
    · omega
    · have := habove₁ s₂ has₂.le hlt; omega
  obtain ⟨_, hcs₁_rail⟩ := hcur_site s₁ ⟨ha_lo.trans has₁.le, hs₁b.trans hb_hi⟩
  have hcur_s₁_ge : m₁ + w ≤ γ_cur s₁ := ceil_add_le_rail_odd hL hw hz hodd_j hcs₁_rail
  have hΓ_a : Γ_cur u_a.1.2 ≤ σ u_a.1.2 := by rwa [hagree u_a.1.2 ha_lo]
  have hΓ_s₁ : σ s₁ ≤ Γ_cur s₁ := by rw [hagree s₁ (ha_lo.trans has₁.le), hσs₁]; omega
  obtain ⟨_, hs_hi, _, hmid_raw, _⟩ :=
    planar_crossing_eq_and_splice_in hΓ_cur hσ
      (by omega) has₁.le (by omega) le_rfl hs₁b hΓ_a hΓ_s₁
  let s := sInf {l : ℕ | u_a.1.2 ≤ l ∧ σ l ≤ Γ_cur l}
  let Γ_mid : ℕ → ℤ := fun l ↦ if l ≤ s then Γ_cur l else σ l
  have hΓ_mid : IsOpenPathInOn η (ladderSet L w k z) ⌈z.2⌉₊ u_b.1.2 Γ_mid := by
    rwa [hL_sub] at hmid_raw
  have hs_le_s₁ : s ≤ s₁ := hs_hi
  have hmid_s₂ : Γ_mid s₂ = σ s₂ := by
    have hnot : ¬ (s₂ ≤ s) := by omega
    simp [Γ_mid, hnot]
  have hmid_b : Γ_mid u_b.1.2 = σ u_b.1.2 := by
    have hnot : ¬ (u_b.1.2 ≤ s) := by omega
    simp [Γ_mid, hnot]
  obtain ⟨_, hns₂_rail⟩ := hnext_site s₂ ⟨ha_lo.trans has₂.le, hs₂b.trans hb_hi⟩
  have hnext_s₂_lt : γ_next s₂ < m₁ := rail_even_lt_ceil hL hw hz hev_succ hns₂_rail
  have hlo₂ : γ_next s₂ ≤ Γ_mid s₂ := by rw [hmid_s₂, hσs₂]; omega
  have hhi₂ : Γ_mid u_b.1.2 ≤ γ_next u_b.1.2 := by rw [hmid_b]; exact hσb_le_next
  have hγ_next_set : IsOpenPathInOn η (ladderSet L w k z)
      (⌈z.2⌉₊ + 12 * L * (j + 1)) (⌈z.2⌉₊ + 12 * L * (j + 1) + 18 * L - 1) γ_next :=
    hγ_next.mono_set hRail_sub
  obtain ⟨_, hs'_hi, _, _, hfinal_raw⟩ :=
    planar_crossing_eq_and_splice_in hγ_next_set hΓ_mid
      (ha_lo.trans has₂.le) hs₂b (by omega) (by omega) le_rfl hlo₂ hhi₂
  let s' := sInf {l : ℕ | s₂ ≤ l ∧ Γ_mid l ≤ γ_next l}
  have hs'_le_b : s' ≤ u_b.1.2 := hs'_hi
  refine ⟨fun l ↦ if l ≤ s' then Γ_mid l else γ_next l, by rwa [hL_sub] at hfinal_raw,
    fun l hl ↦ ?_⟩
  have hnot : ¬ (l ≤ s') := by omega
  simp [hnot]

private lemma ladder_step_splice {L : ℕ} (hL : 1 ≤ L) {w : ℤ} (hw : 2 ≤ w) {k : ℕ}
    {z : ℝ × ℝ} (hz : 0 ≤ z.2) {η : EvenLatticeSite → Bool}
    {j : ℕ} (hj : j + 1 < k)
    {Γ_cur γ_cur γ_next : ℕ → ℤ}
    (hΓ_cur : IsOpenPathInOn η (ladderSet L w k z)
      ⌈z.2⌉₊ (⌈z.2⌉₊ + 12 * L * j + 18 * L - 1) Γ_cur)
    (hγ_cur : IsOpenPathInOn η (ladderRail L w z j)
      (⌈z.2⌉₊ + 12 * L * j) (⌈z.2⌉₊ + 12 * L * j + 18 * L - 1) γ_cur)
    (hagree : ∀ l, ⌈z.2⌉₊ + 12 * L * (j + 1) ≤ l → Γ_cur l = γ_cur l)
    (hγ_next : IsOpenPathInOn η (ladderRail L w z (j + 1))
      (⌈z.2⌉₊ + 12 * L * (j + 1)) (⌈z.2⌉₊ + 12 * L * (j + 1) + 18 * L - 1) γ_next)
    (hW : if Even j then η ∈ rightCrossEvent (ladderRung L w z j)
      else η ∈ leftCrossEvent (ladderRung L w z j)) :
    ∃ Γ_next : ℕ → ℤ,
      IsOpenPathInOn η (ladderSet L w k z)
        ⌈z.2⌉₊ (⌈z.2⌉₊ + 12 * L * (j + 1) + 18 * L - 1) Γ_next ∧
      (∀ l, ⌈z.2⌉₊ + 12 * L * (j + 2) ≤ l → Γ_next l = γ_next l) := by
  by_cases hev : Even j
  · simp only [hev, ↓reduceIte] at hW
    exact ladder_step_splice_even hL hw hz hj hev hΓ_cur hγ_cur hagree hγ_next hW
  · simp only [hev, ↓reduceIte] at hW
    exact ladder_step_splice_odd hL hw hz hj (Nat.not_even_iff_odd.mp hev)
      hΓ_cur hγ_cur hagree hγ_next hW

/-- On the ladder event $\mathrm{Lad}(\Lambda_{2k+1}(z))$ with $L \ge 1$, $w \ge 2$, $k \ge 1$,
and $z_2 \ge 0$, there exists an open oriented path inside $\Lambda_{2k+1}(z)$ from height
$\lceil z_2 \rceil_+$ to height $\lceil z_2 \rceil_+ + 6L(2k + 1) - 1$. -/
theorem exists_isOpenPathInOn_of_mem_ladderEvent {L : ℕ} (hL : 1 ≤ L) {w : ℤ} (hw : 2 ≤ w)
    {k : ℕ} (hk : 1 ≤ k) {z : ℝ × ℝ} (hz : 0 ≤ z.2) {η : EvenLatticeSite → Bool}
    (hLad : η ∈ ladderEvent L w k z) :
    ∃ Γ : ℕ → ℤ, IsOpenPathInOn η (ladderSet L w k z)
      ⌈z.2⌉₊ (⌈z.2⌉₊ + 6 * L * (2 * k + 1) - 1) Γ := by
  rw [mem_ladderEvent_iff] at hLad
  obtain ⟨hRails, hRungs⟩ := hLad
  have hw_two : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hRail_path : ∀ j < k, ∃ γ : ℕ → ℤ,
      IsOpenPathInOn η (ladderRail L w z j)
        (⌈z.2⌉₊ + 12 * L * j) (⌈z.2⌉₊ + 12 * L * j + 18 * L - 1) γ := by
    intro j hj
    have hz_j : 0 ≤ z.2 + ((12 * L * j : ℕ) : ℝ) := add_nonneg hz (Nat.cast_nonneg _)
    have hcr := hRails j hj
    rw [ladderRail_def, mem_vertCrossEvent_parallelogramBox_iff hz_j hw_two (by omega : 1 ≤ 18 * L),
      nat_ceil_add_nat hz (12 * L * j), ← ladderRail_def] at hcr
    exact hcr
  have hind : ∀ j : ℕ, (hj : j < k) →
      ∃ Γ : ℕ → ℤ, IsOpenPathInOn η (ladderSet L w k z)
        ⌈z.2⌉₊ (⌈z.2⌉₊ + 12 * L * j + 18 * L - 1) Γ := by
    have haux : ∀ j : ℕ, (hj : j < k) →
        ∃ (Γ γ : ℕ → ℤ),
          IsOpenPathInOn η (ladderSet L w k z)
            ⌈z.2⌉₊ (⌈z.2⌉₊ + 12 * L * j + 18 * L - 1) Γ ∧
          IsOpenPathInOn η (ladderRail L w z j)
            (⌈z.2⌉₊ + 12 * L * j) (⌈z.2⌉₊ + 12 * L * j + 18 * L - 1) γ ∧
          (∀ l, ⌈z.2⌉₊ + 12 * L * (j + 1) ≤ l → Γ l = γ l) := by
      intro j
      induction j with
      | zero =>
        intro hj0
        obtain ⟨γ₀, hγ₀⟩ := hRail_path 0 hj0
        have hΓ₀ : IsOpenPathInOn η (ladderSet L w k z)
            ⌈z.2⌉₊ (⌈z.2⌉₊ + 12 * L * 0 + 18 * L - 1) γ₀ := by
          have h0_eq : ⌈z.2⌉₊ + 12 * L * 0 = ⌈z.2⌉₊ := by simp
          have hγ₀_set := hγ₀.mono_set (ladderRail_subset_ladderSet hj0)
          rwa [h0_eq] at hγ₀_set
        exact ⟨γ₀, γ₀, hΓ₀, hγ₀, fun _ _ ↦ rfl⟩
      | succ j ih =>
        intro hjs
        obtain ⟨Γ_cur, γ_cur, hΓ_cur, hγ_cur, hagree⟩ := ih (by omega)
        obtain ⟨γ_next, hγ_next⟩ := hRail_path (j + 1) hjs
        obtain ⟨Γ_next, hΓ_next, hagree_next⟩ :=
          ladder_step_splice hL hw hz hjs hΓ_cur hγ_cur hagree hγ_next (hRungs j (by omega))
        exact ⟨Γ_next, γ_next, hΓ_next, hγ_next, hagree_next⟩
    intro j hj
    obtain ⟨Γ, _, hΓ, _, _⟩ := haux j hj
    exact ⟨Γ, hΓ⟩
  obtain ⟨Γ, hΓ⟩ := hind (k - 1) (by omega)
  have htop_eq : ⌈z.2⌉₊ + 12 * L * (k - 1) + 18 * L - 1 = ⌈z.2⌉₊ + 6 * L * (2 * k + 1) - 1 := by
    have hmul : 12 * L * (k - 1) + 18 * L = 6 * L * (2 * k + 1) := by
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
      calc
        12 * L * (k - 1) + 18 * L = 6 * L * (2 * (k - 1) + 3) := by ring
        _ = 6 * L * (2 * (k - 1 + 1) + 1) := by ring
        _ = 6 * L * (2 * k + 1) := by rw [hk1]
    rw [Nat.add_assoc ⌈z.2⌉₊, hmul]
  exact ⟨Γ, htop_eq ▸ hΓ⟩

/-- On the ladder event $\mathrm{Lad}(\Lambda_{2k+1}(z))$ with $L \ge 1$, $w \ge 2$, $k \ge 1$,
and $z_2 \ge 0$, the vertical crossing event $C^\uparrow(z + R((3w, 0), (0, 6L(2k + 1))))$
occurs. -/
theorem mem_vertCrossEvent_rectBox_of_mem_ladderEvent {L : ℕ} (hL : 1 ≤ L) {w : ℤ} (hw : 2 ≤ w)
    {k : ℕ} (hk : 1 ≤ k) {z : ℝ × ℝ} (hz : 0 ≤ z.2) {η : EvenLatticeSite → Bool}
    (hLad : η ∈ ladderEvent L w k z) :
    η ∈ vertCrossEvent (parallelogramBox z (3 * (w : ℝ), 0)
      (0, ((6 * L * (2 * k + 1) : ℕ) : ℝ))) := by
  obtain ⟨Γ, hΓ⟩ := exists_isOpenPathInOn_of_mem_ladderEvent hL hw hk hz hLad
  have hw3 : (2 : ℝ) ≤ 3 * (w : ℝ) := by
    have hw_r : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    linarith
  have hc_pos : 1 ≤ 6 * L * (2 * k + 1) := by nlinarith
  rw [mem_vertCrossEvent_parallelogramBox_iff hz hw3 hc_pos]
  have hsub : ladderSet L w k z ⊆
      parallelogramBox z (3 * (w : ℝ), 0) (0, ((6 * L * (2 * k + 1) : ℕ) : ℝ)) := by
    rw [Nat.mul_comm (6 * L) (2 * k + 1)]
    exact ladderSet_subset_rectBox L w k z
  exact ⟨Γ, hΓ.mono_set hsub⟩

/-- Event-inclusion form of `mem_vertCrossEvent_rectBox_of_mem_ladderEvent`: every climbed ladder
crosses its ambient $3w \times 6L(2k + 1)$ rectangular corridor box vertically. -/
theorem ladderEvent_subset_vertCrossEvent_rectBox {L : ℕ} (hL : 1 ≤ L) {w : ℤ} (hw : 2 ≤ w)
    {k : ℕ} (hk : 1 ≤ k) {z : ℝ × ℝ} (hz : 0 ≤ z.2) :
    ladderEvent L w k z ⊆ vertCrossEvent (parallelogramBox z (3 * (w : ℝ), 0)
      (0, ((6 * L * (2 * k + 1) : ℕ) : ℝ))) :=
  fun _ hLad ↦ mem_vertCrossEvent_rectBox_of_mem_ladderEvent hL hw hk hz hLad

/-- Odd-$N$ formulation of ladder path climbing: for every odd $N \ge 3$ and every
$z \in \mathbb{R} \times [0, \infty)$, the ladder event $\mathrm{Lad}(\Lambda_N(z))$ (indexed by
$k = N / 2$ so $N = 2k + 1$) yields both an open oriented path inside $\Lambda_N(z)$ spanning
$[\lceil z_2 \rceil_+, \lceil z_2 \rceil_+ + 6LN - 1]$ and a vertical crossing of
$z + R((3w, 0), (0, 6LN))$. -/
theorem exists_isOpenPathInOn_and_vertCrossEvent_of_odd {L : ℕ} (hL : 1 ≤ L) {w : ℤ} (hw : 2 ≤ w)
    {N : ℕ} (hodd : Odd N) (hN : 3 ≤ N) {z : ℝ × ℝ} (hz : 0 ≤ z.2)
    {η : EvenLatticeSite → Bool} (hLad : η ∈ ladderEvent L w (N / 2) z) :
    (∃ Γ : ℕ → ℤ, IsOpenPathInOn η (ladderSet L w (N / 2) z)
      ⌈z.2⌉₊ (⌈z.2⌉₊ + 6 * L * N - 1) Γ) ∧
    η ∈ vertCrossEvent (parallelogramBox z (3 * (w : ℝ), 0)
      (0, ((6 * L * N : ℕ) : ℝ))) := by
  obtain ⟨k, rfl⟩ := hodd
  have hk_div : (2 * k + 1) / 2 = k := by omega
  have hk : 1 ≤ k := by omega
  rw [hk_div] at hLad ⊢
  exact ⟨exists_isOpenPathInOn_of_mem_ladderEvent hL hw hk hz hLad,
    mem_vertCrossEvent_rectBox_of_mem_ladderEvent hL hw hk hz hLad⟩

/-- At any open renormalized vertex $v \in \mathbb{V}$ whose discarded slab run $\kappa_{v_2}$ is
at least $1$, there exists an open oriented path inside `corridorBox β L w X v` from height
$h_{v_2}$ to height $\tilde h_{v_2} + 6L - 1$. -/
theorem exists_isOpenPathInOn_corridorBox_of_mem_renormVertexOpen {β : ℝ} {L : ℕ} (hL : 1 ≤ L)
    {w : ℤ} (hw : 2 ≤ w) {X : ℕ → Bool} (hX : {k : ℕ | X k = true}.Infinite)
    {v : EvenLatticeSite} (hk : 1 ≤ discardedRun X v.1.2) {η : EvenLatticeSite → Bool}
    (hv : η ∈ renormVertexOpen β L w X v) :
    ∃ Γ : ℕ → ℤ, IsOpenPathInOn η (corridorBox β L w X v)
      (floorBottomHeight L X v.1.2) (floorTopHeight L X v.1.2 + 6 * L - 1) Γ := by
  rw [renormVertexOpen_of_discardedRun_pos β L w X (by omega : 0 < discardedRun X v.1.2)] at hv
  have hz2 : 0 ≤ ((vertexBottomMid β L X v).1 - (3 : ℝ) / 2 * (w : ℝ),
      (vertexBottomMid β L X v).2).2 := by
    rw [vertexBottomMid_snd]; exact Nat.cast_nonneg _
  obtain ⟨Γ, hΓ⟩ := exists_isOpenPathInOn_of_mem_ladderEvent hL hw hk hz2 hv
  have hceil : ⌈((vertexBottomMid β L X v).1 - (3 : ℝ) / 2 * (w : ℝ),
      (vertexBottomMid β L X v).2).2⌉₊ = floorBottomHeight L X v.1.2 := by
    dsimp only; rw [vertexBottomMid_snd, Nat.ceil_natCast]
  have htop : floorBottomHeight L X v.1.2 + 6 * L * (2 * discardedRun X v.1.2 + 1) - 1 =
      floorTopHeight L X v.1.2 + 6 * L - 1 := by
    have hgap := floorTopHeight_eq_floorBottomHeight_add L hX v.1.2
    rw [hgap, slabHeight_def]
    have hmul : discardedRun X v.1.2 * (12 * L) + 6 * L =
        6 * L * (2 * discardedRun X v.1.2 + 1) := by ring
    omega
  rw [hceil, htop, ← vertexLadder_def] at hΓ
  exact ⟨Γ, hΓ.mono_set (vertexLadder_subset_corridorBox β L w X v)⟩

end LadderPath

/-! ### Section 3: Drift Slices and Coherent Reconstruction of Infinite Open Paths -/

section Reconstruction

private lemma exists_site_of_isOpenPathInOn {η : EvenLatticeSite → Bool} {B : Set EvenLatticeSite}
    {h₀ h₁ : ℕ} {γ : ℕ → ℤ} (hγ : IsOpenPathInOn η B h₀ h₁ γ) (h : ℕ)
    (hh : h ∈ Set.Icc h₀ h₁) :
    ∃ z_site ∈ B, z_site.1.1 = γ h ∧ z_site.1.2 = h :=
  ⟨⟨(γ h, h), hγ.1.2.1 h hh⟩, hγ.2 h hh (hγ.1.2.1 h hh), rfl, rfl⟩

private lemma transportBoxPos_slice_bounds {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 1 ≤ L)
    {x₀ : ℝ} {h₀ m : ℕ} {u : EvenLatticeSite}
    (hu : u ∈ transportBoxPos β L (x₀, (h₀ : ℝ))) (hu2 : u.1.2 = h₀ + m * L) :
    x₀ + ((m : ℝ) - 5) * β ≤ (u.1.1 : ℝ) ∧ (u.1.1 : ℝ) < x₀ + ((m : ℝ) - 3) * β := by
  rw [transportBoxPos_def, mem_parallelogramBox_iff] at hu
  obtain ⟨s, ⟨hs0, hs1⟩, t, _, hu1, ht2⟩ := hu
  dsimp only at hu1 ht2
  rw [hu2] at ht2
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_eq : 18 * t = (m : ℝ) := by push_cast at ht2; nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma truncTransportBoxPos_slice_bounds {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 1 ≤ L)
    {x₀ : ℝ} {h₀ m : ℕ} {u : EvenLatticeSite}
    (hu : u ∈ truncTransportBoxPos β L (x₀, (h₀ : ℝ))) (hu2 : u.1.2 = h₀ + m * L) :
    x₀ + ((m : ℝ) - 5) * β ≤ (u.1.1 : ℝ) ∧ (u.1.1 : ℝ) < x₀ + ((m : ℝ) - 3) * β := by
  rw [truncTransportBoxPos_def, mem_parallelogramBox_iff] at hu
  obtain ⟨s, ⟨hs0, hs1⟩, t, _, hu1, ht2⟩ := hu
  dsimp only at hu1 ht2
  rw [hu2] at ht2
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_eq : 6 * t = (m : ℝ) := by push_cast at ht2; nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma transportBoxNeg_slice_bounds {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 1 ≤ L)
    {x₀ : ℝ} {h₀ m : ℕ} {u : EvenLatticeSite}
    (hu : u ∈ transportBoxNeg β L (x₀, (h₀ : ℝ))) (hu2 : u.1.2 = h₀ + m * L) :
    x₀ + (3 - (m : ℝ)) * β ≤ (u.1.1 : ℝ) ∧ (u.1.1 : ℝ) < x₀ + (5 - (m : ℝ)) * β := by
  rw [transportBoxNeg_def, mem_parallelogramBox_iff] at hu
  obtain ⟨s, ⟨hs0, hs1⟩, t, _, hu1, ht2⟩ := hu
  dsimp only at hu1 ht2
  rw [hu2] at ht2
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_eq : 18 * t = (m : ℝ) := by push_cast at ht2; nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma truncTransportBoxNeg_slice_bounds {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 1 ≤ L)
    {x₀ : ℝ} {h₀ m : ℕ} {u : EvenLatticeSite}
    (hu : u ∈ truncTransportBoxNeg β L (x₀, (h₀ : ℝ))) (hu2 : u.1.2 = h₀ + m * L) :
    x₀ + (3 - (m : ℝ)) * β ≤ (u.1.1 : ℝ) ∧ (u.1.1 : ℝ) < x₀ + (5 - (m : ℝ)) * β := by
  rw [truncTransportBoxNeg_def, mem_parallelogramBox_iff] at hu
  obtain ⟨s, ⟨hs0, hs1⟩, t, _, hu1, ht2⟩ := hu
  dsimp only at hu1 ht2
  rw [hu2] at ht2
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_eq : 6 * t = (m : ℝ) := by push_cast at ht2; nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma exists_transport_path {β : ℝ} (hβ : 1 ≤ β) {L : ℕ} (hL : 1 ≤ L)
    {X : ℕ → Bool} {v : EvenLatticeSite} {d : Bool} {η : EvenLatticeSite → Bool}
    (hcr : η ∈ vertCrossEvent (vertexTransportBox β L X d v)) :
    ∃ γ : ℕ → ℤ, IsOpenPathInOn η (vertexTransportBox β L X d v)
      (floorTopHeight L X v.1.2) (floorBottomHeight L X (v.1.2 + 1) + 6 * L - 1) γ := by
  have hz2 : 0 ≤ (vertexTopMid β L X v).2 := by rw [vertexTopMid_snd]; exact Nat.cast_nonneg _
  have hceil : ⌈(vertexTopMid β L X v).2⌉₊ = floorTopHeight L X v.1.2 := by
    rw [vertexTopMid_snd, Nat.ceil_natCast]
  have htop : floorTopHeight L X v.1.2 + 18 * L - 1 =
      floorBottomHeight L X (v.1.2 + 1) + 6 * L - 1 := by
    rw [floorBottomHeight_succ_eq_floorTopHeight_add, slabHeight_def]; omega
  cases d
  · rw [vertexTransportBox_def, transportBox_false, transportBoxNeg_def,
      mem_vertCrossEvent_parallelogramBox_iff (hz := by dsimp only; exact hz2)
        (ha := by linarith) (hc := by omega),
      ← transportBoxNeg_def, ← transportBox_false, ← vertexTransportBox_def] at hcr
    dsimp only at hcr
    rwa [hceil, htop] at hcr
  · rw [vertexTransportBox_def, transportBox_true, transportBoxPos_def,
      mem_vertCrossEvent_parallelogramBox_iff (hz := by dsimp only; exact hz2)
        (ha := by linarith) (hc := by omega),
      ← transportBoxPos_def, ← transportBox_true, ← vertexTransportBox_def] at hcr
    dsimp only at hcr
    rwa [hceil, htop] at hcr

private lemma exists_trunc_transport_path {β : ℝ} (hβ : 1 ≤ β) {L : ℕ} (hL : 1 ≤ L)
    {X : ℕ → Bool} {v : EvenLatticeSite} {d : Bool} {η : EvenLatticeSite → Bool}
    (hcr : η ∈ vertCrossEvent (vertexTruncTransportBox β L X d v)) :
    ∃ γ : ℕ → ℤ, IsOpenPathInOn η (vertexTruncTransportBox β L X d v)
      (floorTopHeight L X v.1.2) (floorTopHeight L X v.1.2 + 6 * L - 1) γ := by
  have hz2 : 0 ≤ (vertexTopMid β L X v).2 := by rw [vertexTopMid_snd]; exact Nat.cast_nonneg _
  have hceil : ⌈(vertexTopMid β L X v).2⌉₊ = floorTopHeight L X v.1.2 := by
    rw [vertexTopMid_snd, Nat.ceil_natCast]
  cases d
  · rw [vertexTruncTransportBox_def, truncTransportBox_false, truncTransportBoxNeg_def,
      mem_vertCrossEvent_parallelogramBox_iff (hz := by dsimp only; exact hz2)
        (ha := by linarith) (hc := by omega),
      ← truncTransportBoxNeg_def, ← truncTransportBox_false, ← vertexTruncTransportBox_def] at hcr
    dsimp only at hcr
    rwa [hceil] at hcr
  · rw [vertexTruncTransportBox_def, truncTransportBox_true, truncTransportBoxPos_def,
      mem_vertCrossEvent_parallelogramBox_iff (hz := by dsimp only; exact hz2)
        (ha := by linarith) (hc := by omega),
      ← truncTransportBoxPos_def, ← truncTransportBox_true, ← vertexTruncTransportBox_def] at hcr
    dsimp only at hcr
    rwa [hceil] at hcr

private lemma arrival_mem_of_transport_path {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 1 ≤ L)
    {X : ℕ → Bool} {v : EvenLatticeSite} {d : Bool} {η : EvenLatticeSite → Bool} {γ : ℕ → ℤ}
    (hγ : IsOpenPathInOn η (vertexTransportBox β L X d v)
      (floorTopHeight L X v.1.2) (floorBottomHeight L X (v.1.2 + 1) + 6 * L - 1) γ) :
    (γ (floorBottomHeight L X (v.1.2 + 1)) : ℝ) ∈
      arrivalInterval β d (stepTarget v d).1.1 := by
  have hh₁_eq : floorBottomHeight L X (v.1.2 + 1) = floorTopHeight L X v.1.2 + 12 * L :=
    floorBottomHeight_succ_eq_floorTopHeight_add L X v.1.2
  have hh₁_mem : floorBottomHeight L X (v.1.2 + 1) ∈ Set.Icc (floorTopHeight L X v.1.2)
      (floorBottomHeight L X (v.1.2 + 1) + 6 * L - 1) := ⟨by omega, by omega⟩
  obtain ⟨z_site, hsite, hz1, hz2⟩ :=
    exists_site_of_isOpenPathInOn hγ (floorBottomHeight L X (v.1.2 + 1)) hh₁_mem
  have hΔ := colRounding_def β
  have hvtop : vertexTopMid β L X v =
      ((v.1.1 : ℝ) * (colSpacing β : ℝ), (floorTopHeight L X v.1.2 : ℝ)) :=
    Prod.ext (vertexTopMid_fst β L X v) (vertexTopMid_snd β L X v)
  cases d
  · rw [vertexTransportBox_def, transportBox_false, hvtop] at hsite
    obtain ⟨hlo, hhi⟩ := transportBoxNeg_slice_bounds hβ hL (m := 12) hsite (hz2.trans hh₁_eq)
    rw [hz1] at hlo hhi
    rw [arrivalInterval_false, mem_arrivalIntervalNeg_iff]
    have hst : ((stepTarget v false).1.1 : ℝ) = (v.1.1 : ℝ) - 1 := by simp [stepTarget_false_val]
    rw [hst]; push_cast at hlo hhi ⊢; exact ⟨by linarith, by linarith⟩
  · rw [vertexTransportBox_def, transportBox_true, hvtop] at hsite
    obtain ⟨hlo, hhi⟩ := transportBoxPos_slice_bounds hβ hL (m := 12) hsite (hz2.trans hh₁_eq)
    rw [hz1] at hlo hhi
    rw [arrivalInterval_true, mem_arrivalIntervalPos_iff]
    have hst : ((stepTarget v true).1.1 : ℝ) = (v.1.1 : ℝ) + 1 := by simp [stepTarget_true_val]
    rw [hst]; push_cast at hlo hhi ⊢; exact ⟨by linarith, by linarith⟩

private lemma arrival_drift5_bounds {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 1 ≤ L)
    {X : ℕ → Bool} {v : EvenLatticeSite} {d : Bool} {η : EvenLatticeSite → Bool} {γ : ℕ → ℤ}
    (hγ : IsOpenPathInOn η (vertexTransportBox β L X d v)
      (floorTopHeight L X v.1.2) (floorBottomHeight L X (v.1.2 + 1) + 6 * L - 1) γ) :
    if d then
      ((stepTarget v d).1.1 : ℝ) * (colSpacing β : ℝ) + 2 * β ≤
        (γ (floorBottomHeight L X (v.1.2 + 1) + 5 * L) : ℝ)
    else
      (γ (floorBottomHeight L X (v.1.2 + 1) + 5 * L) : ℝ) <
        ((stepTarget v d).1.1 : ℝ) * (colSpacing β : ℝ) - 2 * β := by
  have hh₅_eq : floorBottomHeight L X (v.1.2 + 1) + 5 * L =
      floorTopHeight L X v.1.2 + 17 * L := by
    rw [floorBottomHeight_succ_eq_floorTopHeight_add, slabHeight_def]; ring
  have hh₅_mem : floorBottomHeight L X (v.1.2 + 1) + 5 * L ∈ Set.Icc (floorTopHeight L X v.1.2)
      (floorBottomHeight L X (v.1.2 + 1) + 6 * L - 1) := ⟨by omega, by omega⟩
  obtain ⟨z_site, hsite, hz1, hz2⟩ :=
    exists_site_of_isOpenPathInOn hγ (floorBottomHeight L X (v.1.2 + 1) + 5 * L) hh₅_mem
  have hΔ := colRounding_def β
  have hΔ_nn := colRounding_nonneg β
  have hvtop : vertexTopMid β L X v =
      ((v.1.1 : ℝ) * (colSpacing β : ℝ), (floorTopHeight L X v.1.2 : ℝ)) :=
    Prod.ext (vertexTopMid_fst β L X v) (vertexTopMid_snd β L X v)
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [vertexTransportBox_def, transportBox_false, hvtop] at hsite
    obtain ⟨_, hhi⟩ := transportBoxNeg_slice_bounds hβ hL (m := 17) hsite (hz2.trans hh₅_eq)
    rw [hz1] at hhi
    have hst : ((stepTarget v false).1.1 : ℝ) = (v.1.1 : ℝ) - 1 := by simp [stepTarget_false_val]
    rw [hst]; push_cast at hhi ⊢; linarith
  · simp only [↓reduceIte]
    rw [vertexTransportBox_def, transportBox_true, hvtop] at hsite
    obtain ⟨hlo, _⟩ := transportBoxPos_slice_bounds hβ hL (m := 17) hsite (hz2.trans hh₅_eq)
    rw [hz1] at hlo
    have hst : ((stepTarget v true).1.1 : ℝ) = (v.1.1 : ℝ) + 1 := by simp [stepTarget_true_val]
    rw [hst]; push_cast at hlo ⊢; linarith

private lemma corridor_path_x_bounds {β : ℝ} {L : ℕ} {w : ℤ} (hw : 2 ≤ w)
    {X : ℕ → Bool} {v : EvenLatticeSite} {u : EvenLatticeSite}
    (hu : u ∈ corridorBox β L w X v) :
    (v.1.1 : ℝ) * (colSpacing β : ℝ) - (3 : ℝ) / 2 * (w : ℝ) ≤ (u.1.1 : ℝ) ∧
      (u.1.1 : ℝ) < (v.1.1 : ℝ) * (colSpacing β : ℝ) + (3 : ℝ) / 2 * (w : ℝ) := by
  rw [corridorBox_def, mem_parallelogramBox_iff] at hu
  obtain ⟨s, ⟨hs0, hs1⟩, _, _, hu1, _⟩ := hu
  simp only [vertexBottomMid_fst, mul_zero, add_zero] at hu1
  have hw_r : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  exact ⟨by nlinarith, by nlinarith⟩

private lemma vertex_relay_step {β : ℝ} {L : ℕ} (hL : 1 ≤ L) {w : ℤ} (hw : 2 ≤ w)
    (hwβ : 3 * (w : ℝ) + 4 ≤ 2 * β) {X : ℕ → Bool} (hX : {k : ℕ | X k = true}.Infinite)
    {η : EvenLatticeSite → Bool} {h₀ : ℕ} {v_prev : EvenLatticeSite} {d_prev : Bool}
    (hh₀ : h₀ ≤ floorBottomHeight L X (v_prev.1.2 + 1))
    {P_prev γ_prev : ℕ → ℤ}
    (hP_prev : IsOpenPathOn η h₀ (floorBottomHeight L X (v_prev.1.2 + 1) + 6 * L - 1) P_prev)
    (hγ_prev : IsOpenPathInOn η (vertexTransportBox β L X d_prev v_prev)
      (floorTopHeight L X v_prev.1.2)
      (floorBottomHeight L X (v_prev.1.2 + 1) + 6 * L - 1) γ_prev)
    (hagree_prev : ∀ l ∈ Set.Icc (floorBottomHeight L X (v_prev.1.2 + 1))
      (floorBottomHeight L X (v_prev.1.2 + 1) + 6 * L - 1), P_prev l = γ_prev l)
    (hv_open : η ∈ renormVertexOpen β L w X (stepTarget v_prev d_prev)) :
    let u := stepTarget v_prev d_prev
    ∃ P_relay : ℕ → ℤ,
      IsOpenPathOn η h₀ (floorTopHeight L X u.1.2 + 6 * L - 1) P_relay ∧
      (∀ l, l ≤ floorBottomHeight L X u.1.2 → P_relay l = P_prev l) ∧
      (u.1.1 : ℝ) * (colSpacing β : ℝ) - 3 * β ≤ (P_relay (floorTopHeight L X u.1.2) : ℝ) ∧
      (P_relay (floorTopHeight L X u.1.2) : ℝ) < (u.1.1 : ℝ) * (colSpacing β : ℝ) + 3 * β := by
  intro u
  have hw_r : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hβ5 : 5 ≤ β := by linarith
  have hβ0 : 0 < β := by linarith
  have hΔ_nn := colRounding_nonneg β
  have hΔ_lt := colRounding_lt_two β
  have hu2 : u.1.2 = v_prev.1.2 + 1 := stepTarget_snd v_prev d_prev
  have hh_u_eq : floorBottomHeight L X (v_prev.1.2 + 1) = floorBottomHeight L X u.1.2 := by
    rw [← hu2]
  have harr : (γ_prev (floorBottomHeight L X (v_prev.1.2 + 1)) : ℝ) ∈
      arrivalInterval β d_prev u.1.1 := arrival_mem_of_transport_path hβ0 hL hγ_prev
  have hdr5 : if d_prev then
      (u.1.1 : ℝ) * (colSpacing β : ℝ) + 2 * β ≤
        (γ_prev (floorBottomHeight L X (v_prev.1.2 + 1) + 5 * L) : ℝ)
    else
      (γ_prev (floorBottomHeight L X (v_prev.1.2 + 1) + 5 * L) : ℝ) <
        (u.1.1 : ℝ) * (colSpacing β : ℝ) - 2 * β := arrival_drift5_bounds hβ0 hL hγ_prev
  rw [hh_u_eq] at harr hdr5 hP_prev hγ_prev hagree_prev hh₀
  by_cases hk0 : discardedRun X u.1.2 = 0
  · have hht_eq : floorTopHeight L X u.1.2 = floorBottomHeight L X u.1.2 := by
      rw [floorTopHeight_eq_floorBottomHeight_add L hX u.1.2, hk0, zero_mul, add_zero]
    refine ⟨P_prev, by rwa [hht_eq], fun _ _ ↦ rfl, ?_, ?_⟩
    · rw [hht_eq, hagree_prev _ ⟨le_rfl, by omega⟩]
      cases d_prev
      · rw [arrivalInterval_false, mem_arrivalIntervalNeg_iff] at harr; linarith [harr.1]
      · rw [arrivalInterval_true, mem_arrivalIntervalPos_iff] at harr; linarith [harr.1]
    · rw [hht_eq, hagree_prev _ ⟨le_rfl, by omega⟩]
      cases d_prev
      · rw [arrivalInterval_false, mem_arrivalIntervalNeg_iff] at harr; linarith [harr.2]
      · rw [arrivalInterval_true, mem_arrivalIntervalPos_iff] at harr; linarith [harr.2]
  · have hk1 : 1 ≤ discardedRun X u.1.2 := Nat.pos_of_ne_zero hk0
    obtain ⟨Γ_u, hΓ_u⟩ :=
      exists_isOpenPathInOn_corridorBox_of_mem_renormVertexOpen hL hw hX hk1 hv_open
    have hht_ge : floorBottomHeight L X u.1.2 + 12 * L ≤ floorTopHeight L X u.1.2 := by
      have hgap := floorTopHeight_eq_floorBottomHeight_add L hX u.1.2
      rw [slabHeight_def] at hgap
      nlinarith
    have hΓ_bounds : ∀ h ∈ Set.Icc (floorBottomHeight L X u.1.2)
        (floorTopHeight L X u.1.2 + 6 * L - 1),
        (u.1.1 : ℝ) * (colSpacing β : ℝ) - (3 : ℝ) / 2 * (w : ℝ) ≤ (Γ_u h : ℝ) ∧
          (Γ_u h : ℝ) < (u.1.1 : ℝ) * (colSpacing β : ℝ) + (3 : ℝ) / 2 * (w : ℝ) := by
      intro h hh
      exact corridor_path_x_bounds hw (hΓ_u.2 h hh (hΓ_u.1.2.1 h hh))
    have hΓ_0 := hΓ_bounds (floorBottomHeight L X u.1.2) ⟨le_rfl, by omega⟩
    have hΓ_5 := hΓ_bounds (floorBottomHeight L X u.1.2 + 5 * L) ⟨by omega, by omega⟩
    have hP_0_eq : P_prev (floorBottomHeight L X u.1.2) = γ_prev (floorBottomHeight L X u.1.2) :=
      hagree_prev _ ⟨le_rfl, by omega⟩
    have hP_5_eq : P_prev (floorBottomHeight L X u.1.2 + 5 * L) =
        γ_prev (floorBottomHeight L X u.1.2 + 5 * L) :=
      hagree_prev _ ⟨by omega, by omega⟩
    cases d_prev
    · simp only [Bool.false_eq_true, ↓reduceIte] at hdr5
      rw [arrivalInterval_false, mem_arrivalIntervalNeg_iff] at harr
      have hlo : Γ_u (floorBottomHeight L X u.1.2) ≤ P_prev (floorBottomHeight L X u.1.2) := by
        rw [hP_0_eq]; exact (Int.cast_le (R := ℝ)).mp (by linarith [hΓ_0.2, harr.1])
      have hhi : P_prev (floorBottomHeight L X u.1.2 + 5 * L) ≤
          Γ_u (floorBottomHeight L X u.1.2 + 5 * L) := by
        rw [hP_5_eq]; exact (Int.cast_le (R := ℝ)).mp (by linarith [hΓ_5.1, hdr5])
      obtain ⟨hs_ge, hs_le, _, _, hsp⟩ :=
        planar_crossing_eq_and_splice hΓ_u.1 hP_prev le_rfl (by omega)
          (by omega) hh₀ (by omega) hlo hhi
      let s := sInf {l : ℕ | floorBottomHeight L X u.1.2 ≤ l ∧ P_prev l ≤ Γ_u l}
      have hs_ge' : floorBottomHeight L X u.1.2 ≤ s := hs_ge
      have hs_le' : s ≤ floorBottomHeight L X u.1.2 + 5 * L := hs_le
      refine ⟨fun l ↦ if l ≤ s then P_prev l else Γ_u l, hsp, fun l hl ↦ ?_, ?_, ?_⟩
      · have hls : l ≤ s := hl.trans hs_ge'; simp [hls]
      · have hnot : ¬ (floorTopHeight L X u.1.2 ≤ s) := by omega
        simp only [hnot, ↓reduceIte]
        have hbt := hΓ_bounds (floorTopHeight L X u.1.2) ⟨by omega, by omega⟩
        linarith [hbt.1]
      · have hnot : ¬ (floorTopHeight L X u.1.2 ≤ s) := by omega
        simp only [hnot, ↓reduceIte]
        have hbt := hΓ_bounds (floorTopHeight L X u.1.2) ⟨by omega, by omega⟩
        linarith [hbt.2]
    · simp only [↓reduceIte] at hdr5
      rw [arrivalInterval_true, mem_arrivalIntervalPos_iff] at harr
      have hlo : P_prev (floorBottomHeight L X u.1.2) ≤ Γ_u (floorBottomHeight L X u.1.2) := by
        rw [hP_0_eq]; exact (Int.cast_le (R := ℝ)).mp (by linarith [hΓ_0.1, harr.2])
      have hhi : Γ_u (floorBottomHeight L X u.1.2 + 5 * L) ≤
          P_prev (floorBottomHeight L X u.1.2 + 5 * L) := by
        rw [hP_5_eq]; exact (Int.cast_le (R := ℝ)).mp (by linarith [hΓ_5.2, hdr5])
      obtain ⟨hs_ge, hs_le, _, hsp, _⟩ :=
        planar_crossing_eq_and_splice hP_prev hΓ_u.1 hh₀ (by omega)
          (by omega) le_rfl (by omega) hlo hhi
      let s := sInf {l : ℕ | floorBottomHeight L X u.1.2 ≤ l ∧ Γ_u l ≤ P_prev l}
      have hs_ge' : floorBottomHeight L X u.1.2 ≤ s := hs_ge
      have hs_le' : s ≤ floorBottomHeight L X u.1.2 + 5 * L := hs_le
      refine ⟨fun l ↦ if l ≤ s then P_prev l else Γ_u l, hsp, fun l hl ↦ ?_, ?_, ?_⟩
      · have hls : l ≤ s := hl.trans hs_ge'; simp [hls]
      · have hnot : ¬ (floorTopHeight L X u.1.2 ≤ s) := by omega
        simp only [hnot, ↓reduceIte]
        have hbt := hΓ_bounds (floorTopHeight L X u.1.2) ⟨by omega, by omega⟩
        linarith [hbt.1]
      · have hnot : ¬ (floorTopHeight L X u.1.2 ≤ s) := by omega
        simp only [hnot, ↓reduceIte]
        have hbt := hΓ_bounds (floorTopHeight L X u.1.2) ⟨by omega, by omega⟩
        linarith [hbt.2]

private lemma departure_splice_step {β : ℝ} (hβ : 5 ≤ β) {L : ℕ} (hL : 1 ≤ L)
    {X : ℕ → Bool} (hX : {k : ℕ | X k = true}.Infinite) {η : EvenLatticeSite → Bool}
    {h₀ : ℕ} {u : EvenLatticeSite} {d_next : Bool}
    (hh₀ : h₀ ≤ floorBottomHeight L X u.1.2)
    {P_relay γ_next γ_opp : ℕ → ℤ}
    (hP_relay : IsOpenPathOn η h₀ (floorTopHeight L X u.1.2 + 6 * L - 1) P_relay)
    (hrelay_lo : (u.1.1 : ℝ) * (colSpacing β : ℝ) - 3 * β ≤
      (P_relay (floorTopHeight L X u.1.2) : ℝ))
    (hrelay_hi : (P_relay (floorTopHeight L X u.1.2) : ℝ) <
      (u.1.1 : ℝ) * (colSpacing β : ℝ) + 3 * β)
    (hγ_next : IsOpenPathInOn η (vertexTransportBox β L X d_next u)
      (floorTopHeight L X u.1.2) (floorBottomHeight L X (u.1.2 + 1) + 6 * L - 1) γ_next)
    (hγ_opp : IsOpenPathInOn η (vertexTruncTransportBox β L X (!d_next) u)
      (floorTopHeight L X u.1.2) (floorTopHeight L X u.1.2 + 6 * L - 1) γ_opp) :
    ∃ P_next : ℕ → ℤ,
      IsOpenPathOn η h₀ (floorBottomHeight L X (u.1.2 + 1) + 6 * L - 1) P_next ∧
      (∀ l, l ≤ floorBottomHeight L X u.1.2 → P_next l = P_relay l) ∧
      (∀ l ∈ Set.Icc (floorBottomHeight L X (u.1.2 + 1))
        (floorBottomHeight L X (u.1.2 + 1) + 6 * L - 1), P_next l = γ_next l) := by
  have hβ0 : 0 < β := by linarith
  let x_u : ℝ := (u.1.1 : ℝ) * (colSpacing β : ℝ)
  have hh_bot_le_top : floorBottomHeight L X u.1.2 ≤ floorTopHeight L X u.1.2 :=
    floorBottomHeight_le_floorTopHeight L hX u.1.2
  have hh_next_eq : floorBottomHeight L X (u.1.2 + 1) = floorTopHeight L X u.1.2 + 12 * L :=
    floorBottomHeight_succ_eq_floorTopHeight_add L X u.1.2
  have hutop : vertexTopMid β L X u = (x_u, (floorTopHeight L X u.1.2 : ℝ)) :=
    Prod.ext (vertexTopMid_fst β L X u) (vertexTopMid_snd β L X u)
  cases d_next
  · -- Outgoing direction `false` (`-`): `γ_next` is full Neg, `γ_opp` is trunc Pos
    have hpos_0 : (γ_opp (floorTopHeight L X u.1.2) : ℝ) < x_u - 3 * β := by
      obtain ⟨z_s, hs, hz1, hz2⟩ :=
        exists_site_of_isOpenPathInOn hγ_opp (floorTopHeight L X u.1.2) ⟨le_rfl, by omega⟩
      rw [Bool.not_false, vertexTruncTransportBox_def, truncTransportBox_true, hutop] at hs
      have hb := (truncTransportBoxPos_slice_bounds hβ0 hL (m := 0) hs (by simp [hz2])).2
      rw [hz1] at hb; push_cast at hb; linarith
    have hpos_5 : x_u ≤ (γ_opp (floorTopHeight L X u.1.2 + 5 * L) : ℝ) := by
      obtain ⟨z_s, hs, hz1, hz2⟩ :=
        exists_site_of_isOpenPathInOn hγ_opp (floorTopHeight L X u.1.2 + 5 * L) ⟨by omega, by omega⟩
      rw [Bool.not_false, vertexTruncTransportBox_def, truncTransportBox_true, hutop] at hs
      have hb := (truncTransportBoxPos_slice_bounds hβ0 hL (m := 5) hs hz2).1
      rw [hz1] at hb; push_cast at hb; linarith
    have hneg_0 : x_u + 3 * β ≤ (γ_next (floorTopHeight L X u.1.2) : ℝ) := by
      obtain ⟨z_s, hs, hz1, hz2⟩ :=
        exists_site_of_isOpenPathInOn hγ_next (floorTopHeight L X u.1.2) ⟨le_rfl, by omega⟩
      rw [vertexTransportBox_def, transportBox_false, hutop] at hs
      have hb := (transportBoxNeg_slice_bounds hβ0 hL (m := 0) hs (by simp [hz2])).1
      rw [hz1] at hb; push_cast at hb; linarith
    have hneg_5 : (γ_next (floorTopHeight L X u.1.2 + 5 * L) : ℝ) < x_u := by
      obtain ⟨z_s, hs, hz1, hz2⟩ :=
        exists_site_of_isOpenPathInOn hγ_next (floorTopHeight L X u.1.2 + 5 * L)
          ⟨by omega, by omega⟩
      rw [vertexTransportBox_def, transportBox_false, hutop] at hs
      have hb := (transportBoxNeg_slice_bounds hβ0 hL (m := 5) hs hz2).2
      rw [hz1] at hb; push_cast at hb; linarith
    have hlt₁ : γ_opp (floorTopHeight L X u.1.2) < P_relay (floorTopHeight L X u.1.2) :=
      Int.cast_lt.mp (hpos_0.trans_le hrelay_lo)
    have hlt₂ : P_relay (floorTopHeight L X u.1.2) < γ_next (floorTopHeight L X u.1.2) :=
      Int.cast_lt.mp (hrelay_hi.trans_le hneg_0)
    have hhi_5 : γ_next (floorTopHeight L X u.1.2 + 5 * L) ≤
        γ_opp (floorTopHeight L X u.1.2 + 5 * L) :=
      Int.cast_le.mp (hneg_5.trans_le hpos_5).le
    obtain ⟨hs'_lo, hs'_hi, hs'_eq, hsp_pos_neg, _⟩ :=
      planar_crossing_eq_and_splice hγ_opp.1 hγ_next.1 le_rfl (by omega)
        (by omega) le_rfl (by omega) (hlt₁.trans hlt₂).le hhi_5
    let s' := sInf {l : ℕ | floorTopHeight L X u.1.2 ≤ l ∧ γ_next l ≤ γ_opp l}
    have hs'_hi' : s' ≤ floorTopHeight L X u.1.2 + 5 * L := hs'_hi
    obtain ⟨s'', ⟨hs''_gt, hs''_le⟩, hmeet⟩ :=
      planar_middle_path_meets hγ_opp.1 hγ_next.1 hP_relay
        le_rfl hs'_lo (by omega) le_rfl (by omega)
        (hh₀.trans hh_bot_le_top) (by omega) hlt₁ hlt₂ hs'_eq
    have hs''_le' : s'' ≤ s' := hs''_le
    rcases hmeet with hmeet_pos | hmeet_neg
    · let sp : ℕ → ℤ := fun l ↦ if l ≤ s' then γ_opp l else γ_next l
      have hsp_eq : P_relay s'' = sp s'' := by simp [sp, hs''_le', hmeet_pos]
      have hfinal := splice_isOpenPathOn_at_eq hP_relay hsp_pos_neg
        (hh₀.trans (hh_bot_le_top.trans hs''_gt.le)) (by omega)
        hs''_gt.le (by omega) hsp_eq
      refine ⟨fun l ↦ if l ≤ s'' then P_relay l else sp l, hfinal, fun l hl ↦ ?_,
        fun l ⟨hl1, _⟩ ↦ ?_⟩
      · have hls : l ≤ s'' := (hl.trans hh_bot_le_top).trans hs''_gt.le; simp [hls]
      · have hn1 : ¬ (l ≤ s'') := by omega
        have hn2 : ¬ (l ≤ s') := by omega
        simp [sp, hn1, hn2]
    · have hfinal := splice_isOpenPathOn_at_eq hP_relay hγ_next.1
        (hh₀.trans (hh_bot_le_top.trans hs''_gt.le)) (by omega)
        hs''_gt.le (by omega) hmeet_neg
      refine ⟨fun l ↦ if l ≤ s'' then P_relay l else γ_next l, hfinal, fun l hl ↦ ?_,
        fun l ⟨hl1, _⟩ ↦ ?_⟩
      · have hls : l ≤ s'' := (hl.trans hh_bot_le_top).trans hs''_gt.le; simp [hls]
      · have hn1 : ¬ (l ≤ s'') := by omega
        simp [hn1]
  · -- Outgoing direction `true` (`+`): `γ_next` is full Pos, `γ_opp` is trunc Neg
    have hpos_0 : (γ_next (floorTopHeight L X u.1.2) : ℝ) < x_u - 3 * β := by
      obtain ⟨z_s, hs, hz1, hz2⟩ :=
        exists_site_of_isOpenPathInOn hγ_next (floorTopHeight L X u.1.2) ⟨le_rfl, by omega⟩
      rw [vertexTransportBox_def, transportBox_true, hutop] at hs
      have hb := (transportBoxPos_slice_bounds hβ0 hL (m := 0) hs (by simp [hz2])).2
      rw [hz1] at hb; push_cast at hb; linarith
    have hpos_5 : x_u ≤ (γ_next (floorTopHeight L X u.1.2 + 5 * L) : ℝ) := by
      obtain ⟨z_s, hs, hz1, hz2⟩ :=
        exists_site_of_isOpenPathInOn hγ_next (floorTopHeight L X u.1.2 + 5 * L)
          ⟨by omega, by omega⟩
      rw [vertexTransportBox_def, transportBox_true, hutop] at hs
      have hb := (transportBoxPos_slice_bounds hβ0 hL (m := 5) hs hz2).1
      rw [hz1] at hb; push_cast at hb; linarith
    have hneg_0 : x_u + 3 * β ≤ (γ_opp (floorTopHeight L X u.1.2) : ℝ) := by
      obtain ⟨z_s, hs, hz1, hz2⟩ :=
        exists_site_of_isOpenPathInOn hγ_opp (floorTopHeight L X u.1.2) ⟨le_rfl, by omega⟩
      rw [Bool.not_true, vertexTruncTransportBox_def, truncTransportBox_false, hutop] at hs
      have hb := (truncTransportBoxNeg_slice_bounds hβ0 hL (m := 0) hs (by simp [hz2])).1
      rw [hz1] at hb; push_cast at hb; linarith
    have hneg_5 : (γ_opp (floorTopHeight L X u.1.2 + 5 * L) : ℝ) < x_u := by
      obtain ⟨z_s, hs, hz1, hz2⟩ :=
        exists_site_of_isOpenPathInOn hγ_opp (floorTopHeight L X u.1.2 + 5 * L) ⟨by omega, by omega⟩
      rw [Bool.not_true, vertexTruncTransportBox_def, truncTransportBox_false, hutop] at hs
      have hb := (truncTransportBoxNeg_slice_bounds hβ0 hL (m := 5) hs hz2).2
      rw [hz1] at hb; push_cast at hb; linarith
    have hlt₁ : γ_next (floorTopHeight L X u.1.2) < P_relay (floorTopHeight L X u.1.2) :=
      Int.cast_lt.mp (hpos_0.trans_le hrelay_lo)
    have hlt₂ : P_relay (floorTopHeight L X u.1.2) < γ_opp (floorTopHeight L X u.1.2) :=
      Int.cast_lt.mp (hrelay_hi.trans_le hneg_0)
    have hhi_5 : γ_opp (floorTopHeight L X u.1.2 + 5 * L) ≤
        γ_next (floorTopHeight L X u.1.2 + 5 * L) :=
      Int.cast_le.mp (hneg_5.trans_le hpos_5).le
    obtain ⟨hs'_lo, hs'_hi, hs'_eq, _, hsp_neg_pos⟩ :=
      planar_crossing_eq_and_splice hγ_next.1 hγ_opp.1 le_rfl (by omega)
        (by omega) le_rfl (by omega) (hlt₁.trans hlt₂).le hhi_5
    let s' := sInf {l : ℕ | floorTopHeight L X u.1.2 ≤ l ∧ γ_opp l ≤ γ_next l}
    have hs'_hi' : s' ≤ floorTopHeight L X u.1.2 + 5 * L := hs'_hi
    obtain ⟨s'', ⟨hs''_gt, hs''_le⟩, hmeet⟩ :=
      planar_middle_path_meets hγ_next.1 hγ_opp.1 hP_relay
        le_rfl hs'_lo (by omega) le_rfl (by omega)
        (hh₀.trans hh_bot_le_top) (by omega) hlt₁ hlt₂ hs'_eq
    have hs''_le' : s'' ≤ s' := hs''_le
    rcases hmeet with hmeet_pos | hmeet_neg
    · have hfinal := splice_isOpenPathOn_at_eq hP_relay hγ_next.1
        (hh₀.trans (hh_bot_le_top.trans hs''_gt.le)) (by omega)
        hs''_gt.le (by omega) hmeet_pos
      refine ⟨fun l ↦ if l ≤ s'' then P_relay l else γ_next l, hfinal, fun l hl ↦ ?_,
        fun l ⟨hl1, _⟩ ↦ ?_⟩
      · have hls : l ≤ s'' := (hl.trans hh_bot_le_top).trans hs''_gt.le; simp [hls]
      · have hn1 : ¬ (l ≤ s'') := by omega
        simp [hn1]
    · let sp : ℕ → ℤ := fun l ↦ if l ≤ s' then γ_opp l else γ_next l
      have hsp_eq : P_relay s'' = sp s'' := by simp [sp, hs''_le', hmeet_neg]
      have hfinal := splice_isOpenPathOn_at_eq hP_relay hsp_neg_pos
        (hh₀.trans (hh_bot_le_top.trans hs''_gt.le)) (by omega)
        hs''_gt.le (by omega) hsp_eq
      refine ⟨fun l ↦ if l ≤ s'' then P_relay l else sp l, hfinal, fun l hl ↦ ?_,
        fun l ⟨hl1, _⟩ ↦ ?_⟩
      · have hls : l ≤ s'' := (hl.trans hh_bot_le_top).trans hs''_gt.le; simp [hls]
      · have hn1 : ¬ (l ≤ s'') := by omega
        have hn2 : ¬ (l ≤ s') := by omega
        simp [sp, hn1, hn2]

private structure ReconstructedStage (η : EvenLatticeSite → Bool) (h₀ h_end h_arr : ℕ)
    (γ_out : ℕ → ℤ) where
  path : ℕ → ℤ
  isOpen : IsOpenPathOn η h₀ h_end path
  agree_end : ∀ l ∈ Set.Icc h_arr h_end, path l = γ_out l

/-- Deterministic reconstruction of an infinite open oriented path on $\widetilde{\mathbb{Z}}^2_+$
(parameterized directly by $\beta \in \mathbb{R}$): for every $L \ge 1$, $w \ge 2$ with
$3w + 4 \le 2\beta$, and every slab-selection sequence $(X_k)_{k \ge 0}$ with infinitely many
retained slabs, if there is an infinite open path on the renormalized lattice $\mathbb{V}$ starting
at floor $0$, then there exists an infinite height-parameterized open oriented path on
$\widetilde{\mathbb{Z}}^2_+$ starting at height $\tilde h_0 = \mathrm{floorTopHeight}\ L\ X\ 0$. -/
theorem exists_isInfiniteOpenPathFrom_of_hasInfiniteRenormOpenPath_beta {β : ℝ} {L : ℕ}
    (hL : 1 ≤ L) {w : ℤ} (hw : 2 ≤ w) (hwβ : 3 * (w : ℝ) + 4 ≤ 2 * β)
    {X : ℕ → Bool} (hX : {k : ℕ | X k = true}.Infinite) {η : EvenLatticeSite → Bool}
    (hRenorm : ∃ v₀ : EvenLatticeSite, v₀.1.2 = 0 ∧ HasInfiniteRenormOpenPath β L w X η v₀) :
    ∃ γ : ℕ → ℤ, IsInfiniteOpenPathFrom η (floorTopHeight L X 0) γ := by
  classical
  obtain ⟨v₀, hv₀, hp⟩ := hRenorm
  rw [hasInfiniteRenormOpenPath_def] at hp
  obtain ⟨v, hv_zero, hv_open, he_step⟩ := hp
  have hw_r : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hβ5 : 5 ≤ β := by linarith
  have hβ1 : 1 ≤ β := by linarith
  have hv_snd : ∀ n : ℕ, (v n).1.2 = n := by
    intro n
    induction n with
    | zero => rw [hv_zero, hv₀]
    | succ n ih =>
      obtain ⟨dn, hvn, _⟩ := he_step n
      rw [hvn, stepTarget_snd, ih]
  let d : ℕ → Bool := fun n ↦ Classical.choose (he_step n)
  have hv_succ : ∀ n : ℕ, v (n + 1) = stepTarget (v n) (d n) := fun n ↦
    (Classical.choose_spec (he_step n)).1
  have he_open : ∀ n : ℕ, η ∈ renormEdgeOpen β L X (v n) (d n) := fun n ↦
    (Classical.choose_spec (he_step n)).2
  have hex_full : ∀ n : ℕ, ∃ γ : ℕ → ℤ,
      IsOpenPathInOn η (vertexTransportBox β L X (d n) (v n))
        (floorTopHeight L X n) (floorBottomHeight L X (n + 1) + 6 * L - 1) γ := by
    intro n
    have hcr := (mem_renormEdgeOpen_iff.mp (he_open n)).1
    have hex := exists_transport_path hβ1 hL hcr
    rwa [hv_snd n] at hex
  have hex_opp : ∀ n : ℕ, ∃ γ : ℕ → ℤ,
      IsOpenPathInOn η (vertexTruncTransportBox β L X (!(d n)) (v n))
        (floorTopHeight L X n) (floorTopHeight L X n + 6 * L - 1) γ := by
    intro n
    have hcr := (mem_renormEdgeOpen_iff.mp (he_open n)).2
    have hex := exists_trunc_transport_path hβ1 hL hcr
    rwa [hv_snd n] at hex
  let γ_full : ℕ → ℕ → ℤ := fun n ↦ Classical.choose (hex_full n)
  have hγ_full : ∀ n : ℕ, IsOpenPathInOn η (vertexTransportBox β L X (d n) (v n))
      (floorTopHeight L X n) (floorBottomHeight L X (n + 1) + 6 * L - 1) (γ_full n) :=
    fun n ↦ Classical.choose_spec (hex_full n)
  let γ_opp : ℕ → ℕ → ℤ := fun n ↦ Classical.choose (hex_opp n)
  have hγ_opp : ∀ n : ℕ, IsOpenPathInOn η (vertexTruncTransportBox β L X (!(d n)) (v n))
      (floorTopHeight L X n) (floorTopHeight L X n + 6 * L - 1) (γ_opp n) :=
    fun n ↦ Classical.choose_spec (hex_opp n)
  have hh₀_le_bot : ∀ n : ℕ, floorTopHeight L X 0 ≤ floorBottomHeight L X (n + 1) := by
    intro n
    rw [floorTopHeight_def, floorBottomHeight_succ]
    exact Nat.mul_le_mul_right _
      (le_trans ((strictMono_retainedSlab hX).monotone (Nat.zero_le n)) (Nat.le_succ _))
  have hstep_stage : ∀ (n : ℕ)
      (st : ReconstructedStage η (floorTopHeight L X 0)
        (floorBottomHeight L X (n + 1) + 6 * L - 1)
        (floorBottomHeight L X (n + 1)) (γ_full n)),
      {st' : ReconstructedStage η (floorTopHeight L X 0)
        (floorBottomHeight L X (n + 2) + 6 * L - 1)
        (floorBottomHeight L X (n + 2)) (γ_full (n + 1)) //
        ∀ l, l ≤ floorBottomHeight L X (n + 1) → st'.path l = st.path l} := by
    intro n st
    have hex_next : ∃ P_next : ℕ → ℤ,
        IsOpenPathOn η (floorTopHeight L X 0) (floorBottomHeight L X (n + 2) + 6 * L - 1) P_next ∧
        (∀ l, l ≤ floorBottomHeight L X (n + 1) → P_next l = st.path l) ∧
        (∀ l ∈ Set.Icc (floorBottomHeight L X (n + 2))
          (floorBottomHeight L X (n + 2) + 6 * L - 1), P_next l = γ_full (n + 1) l) := by
      have hγ_prev_v : IsOpenPathInOn η (vertexTransportBox β L X (d n) (v n))
          (floorTopHeight L X (v n).1.2)
          (floorBottomHeight L X ((v n).1.2 + 1) + 6 * L - 1) (γ_full n) := by
        rw [hv_snd n]; exact hγ_full n
      have hP_prev_v : IsOpenPathOn η (floorTopHeight L X 0)
          (floorBottomHeight L X ((v n).1.2 + 1) + 6 * L - 1) st.path := by
        rw [hv_snd n]; exact st.isOpen
      have hagree_v : ∀ l ∈ Set.Icc (floorBottomHeight L X ((v n).1.2 + 1))
          (floorBottomHeight L X ((v n).1.2 + 1) + 6 * L - 1),
          st.path l = γ_full n l := by
        rw [hv_snd n]; exact st.agree_end
      have hv_open_u : η ∈ renormVertexOpen β L w X (stepTarget (v n) (d n)) := by
        rw [← hv_succ n]; exact hv_open (n + 1)
      obtain ⟨P_relay, hP_relay, hrel_agree, hrel_lo, hrel_hi⟩ :=
        vertex_relay_step hL hw hwβ hX (by rw [hv_snd n]; exact hh₀_le_bot n)
          hP_prev_v hγ_prev_v hagree_v hv_open_u
      rw [← hv_succ n] at hP_relay hrel_agree hrel_lo hrel_hi
      have hγ_next_u : IsOpenPathInOn η (vertexTransportBox β L X (d (n + 1)) (v (n + 1)))
          (floorTopHeight L X (v (n + 1)).1.2)
          (floorBottomHeight L X ((v (n + 1)).1.2 + 1) + 6 * L - 1) (γ_full (n + 1)) := by
        rw [hv_snd (n + 1)]; exact hγ_full (n + 1)
      have hγ_opp_u : IsOpenPathInOn η (vertexTruncTransportBox β L X (!(d (n + 1))) (v (n + 1)))
          (floorTopHeight L X (v (n + 1)).1.2)
          (floorTopHeight L X (v (n + 1)).1.2 + 6 * L - 1) (γ_opp (n + 1)) := by
        rw [hv_snd (n + 1)]; exact hγ_opp (n + 1)
      obtain ⟨P_next, hP_next, hdep_agree, hdep_end⟩ :=
        departure_splice_step hβ5 hL hX (by rw [hv_snd (n + 1)]; exact hh₀_le_bot n)
          hP_relay hrel_lo hrel_hi hγ_next_u hγ_opp_u
      rw [hv_snd (n + 1)] at hP_next hdep_agree hdep_end
      rw [hv_snd (n + 1)] at hrel_agree
      exact ⟨P_next, hP_next, fun l hl ↦ (hdep_agree l hl).trans (hrel_agree l hl), hdep_end⟩
    let P_next := Classical.choose hex_next
    have hspec := Classical.choose_spec hex_next
    exact ⟨⟨P_next, hspec.1, hspec.2.2⟩, hspec.2.1⟩
  let st₀ : ReconstructedStage η (floorTopHeight L X 0) (floorBottomHeight L X 1 + 6 * L - 1)
      (floorBottomHeight L X 1) (γ_full 0) :=
    ⟨γ_full 0, (hγ_full 0).1, fun _ _ ↦ rfl⟩
  let stages : ∀ n : ℕ, ReconstructedStage η (floorTopHeight L X 0)
      (floorBottomHeight L X (n + 1) + 6 * L - 1)
      (floorBottomHeight L X (n + 1)) (γ_full n) :=
    Nat.rec st₀ fun n st ↦ (hstep_stage n st).1
  have hstages_succ : ∀ n l : ℕ, l ≤ floorBottomHeight L X (n + 1) →
      (stages (n + 1)).path l = (stages n).path l := fun n ↦ (hstep_stage n (stages n)).2
  have hbot_ge : ∀ n : ℕ, n + 1 ≤ floorBottomHeight L X (n + 1) := by
    intro n
    have hn_le : n ≤ retainedSlab X n := (strictMono_retainedSlab hX).id_le n
    rw [floorBottomHeight_succ, slabHeight_def]
    nlinarith
  let γ_inf : ℕ → ℤ := fun l ↦ (stages l).path l
  have hγ_succ_l : ∀ l : ℕ, (stages (l + 1)).path l = γ_inf l := fun l ↦
    hstages_succ l l (Nat.le_succ l |>.trans (hbot_ge l))
  refine ⟨γ_inf, ⟨fun l hl ↦ ?_, fun l hl ↦ ?_, fun l hl hev ↦ ?_⟩⟩
  · have hopen_l := (stages l).isOpen
    have hhi : l ≤ floorBottomHeight L X (l + 1) + 6 * L - 1 := by
      have := hbot_ge l; omega
    exact hopen_l.2.1 l ⟨hl, hhi⟩
  · have hopen_s := (stages (l + 1)).isOpen
    have hlt_end : l < floorBottomHeight L X (l + 2) + 6 * L - 1 := by
      have hb2 : l + 2 ≤ floorBottomHeight L X (l + 2) := hbot_ge (l + 1)
      omega
    have hstep := hopen_s.2.2.1 l hl hlt_end
    rwa [hγ_succ_l l] at hstep
  · have hopen_l := (stages l).isOpen
    have hhi : l ≤ floorBottomHeight L X (l + 1) + 6 * L - 1 := by
      have := hbot_ge l; omega
    exact hopen_l.2.2.2 l hl hhi hev

/-- Cluster-infinity corollary of `exists_isInfiniteOpenPathFrom_of_hasInfiniteRenormOpenPath_beta`:
under the standing grid conditions parameterized by $\beta$, any infinite open path on $\mathbb{V}$
starting at floor $0$ implies that some site $z \in \widetilde{\mathbb{Z}}^2_+$ has an infinite
forward cluster `orientedSiteCluster η z`. -/
theorem exists_infinite_orientedSiteCluster_of_hasInfiniteRenormOpenPath_beta {β : ℝ} {L : ℕ}
    (hL : 1 ≤ L) {w : ℤ} (hw : 2 ≤ w) (hwβ : 3 * (w : ℝ) + 4 ≤ 2 * β)
    {X : ℕ → Bool} (hX : {k : ℕ | X k = true}.Infinite) {η : EvenLatticeSite → Bool}
    (hRenorm : ∃ v₀ : EvenLatticeSite, v₀.1.2 = 0 ∧ HasInfiniteRenormOpenPath β L w X η v₀) :
    ∃ z : EvenLatticeSite, (orientedSiteCluster η z).Infinite := by
  obtain ⟨γ, hγ⟩ :=
    exists_isInfiniteOpenPathFrom_of_hasInfiniteRenormOpenPath_beta hL hw hwβ hX hRenorm
  let h₀ := floorTopHeight L X 0
  have hev₀ : Even (γ h₀ + (h₀ : ℤ)) := hγ.1 h₀ le_rfl
  exact ⟨⟨(γ h₀, h₀), hev₀⟩, infinite_orientedSiteCluster_of_isInfiniteOpenPathFrom hγ hev₀⟩

/-- Origin-specialized form of
`exists_infinite_orientedSiteCluster_of_hasInfiniteRenormOpenPath_beta` for an infinite open
renormalized path starting at `originEvenSite`. -/
theorem exists_infinite_cluster_of_hasInfiniteRenormOpenPath_origin_beta {β : ℝ}
    {L : ℕ} (hL : 1 ≤ L) {w : ℤ} (hw : 2 ≤ w) (hwβ : 3 * (w : ℝ) + 4 ≤ 2 * β)
    {X : ℕ → Bool} (hX : {k : ℕ | X k = true}.Infinite) {η : EvenLatticeSite → Bool}
    (hRenorm : HasInfiniteRenormOpenPath β L w X η originEvenSite) :
    ∃ z : EvenLatticeSite, (orientedSiteCluster η z).Infinite :=
  exists_infinite_orientedSiteCluster_of_hasInfiniteRenormOpenPath_beta hL hw hwβ hX
    ⟨originEvenSite, originEvenSite_snd, hRenorm⟩

/-- Deterministic reconstruction of an infinite open oriented path on $\widetilde{\mathbb{Z}}^2_+$
with $\beta = \alpha L$: for every $\alpha \in \mathbb{R}$, $L \ge 1$, $w \ge 2$ satisfying
$3w + 4 \le 2\alpha L$, and every slab-selection sequence $(X_k)_{k \ge 0}$ with infinitely many
retained slabs, an infinite open path on $\mathbb{V}$ starting at floor $0$ yields an infinite
height-parameterized open path on $\widetilde{\mathbb{Z}}^2_+$ starting at height
`floorTopHeight L X 0`. -/
theorem exists_isInfiniteOpenPathFrom_of_hasInfiniteRenormOpenPath {α : ℝ} {L : ℕ} (hL : 1 ≤ L)
    {w : ℤ} (hw : 2 ≤ w) (hwβ : 3 * (w : ℝ) + 4 ≤ 2 * (α * (L : ℝ)))
    {X : ℕ → Bool} (hX : {k : ℕ | X k = true}.Infinite) {η : EvenLatticeSite → Bool}
    (hRenorm : ∃ v₀ : EvenLatticeSite,
      v₀.1.2 = 0 ∧ HasInfiniteRenormOpenPath (α * (L : ℝ)) L w X η v₀) :
    ∃ γ : ℕ → ℤ, IsInfiniteOpenPathFrom η (floorTopHeight L X 0) γ :=
  exists_isInfiniteOpenPathFrom_of_hasInfiniteRenormOpenPath_beta hL hw hwβ hX hRenorm

/-- Cluster-infinity consequence of `exists_isInfiniteOpenPathFrom_of_hasInfiniteRenormOpenPath`:
under $\beta = \alpha L$ and $3w + 4 \le 2\alpha L$, any infinite open path on $\mathbb{V}$
starting at floor $0$ produces a site $z \in \widetilde{\mathbb{Z}}^2_+$ whose forward cluster
`orientedSiteCluster η z` is infinite. -/
theorem exists_infinite_orientedSiteCluster_of_hasInfiniteRenormOpenPath {α : ℝ} {L : ℕ}
    (hL : 1 ≤ L) {w : ℤ} (hw : 2 ≤ w) (hwβ : 3 * (w : ℝ) + 4 ≤ 2 * (α * (L : ℝ)))
    {X : ℕ → Bool} (hX : {k : ℕ | X k = true}.Infinite) {η : EvenLatticeSite → Bool}
    (hRenorm : ∃ v₀ : EvenLatticeSite,
      v₀.1.2 = 0 ∧ HasInfiniteRenormOpenPath (α * (L : ℝ)) L w X η v₀) :
    ∃ z : EvenLatticeSite, (orientedSiteCluster η z).Infinite :=
  exists_infinite_orientedSiteCluster_of_hasInfiniteRenormOpenPath_beta hL hw hwβ hX hRenorm

/-- Origin-specialized form of `exists_infinite_orientedSiteCluster_of_hasInfiniteRenormOpenPath`
for an infinite open renormalized path starting at `originEvenSite`. -/
theorem exists_infinite_cluster_of_hasInfiniteRenormOpenPath_origin {α : ℝ} {L : ℕ}
    (hL : 1 ≤ L) {w : ℤ} (hw : 2 ≤ w) (hwβ : 3 * (w : ℝ) + 4 ≤ 2 * (α * (L : ℝ)))
    {X : ℕ → Bool} (hX : {k : ℕ | X k = true}.Infinite) {η : EvenLatticeSite → Bool}
    (hRenorm : HasInfiniteRenormOpenPath (α * (L : ℝ)) L w X η originEvenSite) :
    ∃ z : EvenLatticeSite, (orientedSiteCluster η z).Infinite :=
  exists_infinite_orientedSiteCluster_of_hasInfiniteRenormOpenPath hL hw hwβ hX
    ⟨originEvenSite, originEvenSite_snd, hRenorm⟩

end Reconstruction

end Papers.arxiv_2610_18312
