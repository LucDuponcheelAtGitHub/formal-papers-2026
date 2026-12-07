module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39637.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Cartesian Products in $\mathbb{N}^2$ and Negative Answer to Question 5.10

This module formalizes Section 4 (`sections/groups.tex`) of Shisheng Li and
Yong Su, *Solutions to several problems on infinite sumset configurations* (`arXiv:2610.39637v1`),
answering Question 5.10 of Kra, Moreira, Richter, and Robertson negatively under standard Lean
axioms.

Working on $\mathbb{N}_{>0} = \{1, 2, \dots\}$ (`posNatSet`) and canonical relative densities
`AddCommGroup.folnerRelDensity`:
* Given a partition $\mathbb{N}_{>0} = P_0 \sqcup P_1$ and column sets $S_0, S_1 \subseteq
  \mathbb{N}_{>0}$ such that $S_c \cap (P_c + s)$ is finite for every $s \in \mathbb{Z}$ and
  $c \in \{0, 1\}$, the glued union $A = (P_0 \times S_0) \cup (P_1 \times S_1)$ has row fibres
  $A_n = S_c$ for $n \in P_c$ and admits no infinite $B \subseteq \mathbb{N}$ and shift
  $t = (t_1, t_2) \in \mathbb{Z}^2$ with $(b_1 + t_1, b_2 + t_2) \in A$ for all $b_1 < b_2$ in $B$
  (`lem_criterion`).
* The scale-$4^k$ construction `example4kSet` satisfies $m < 15 |s|$ for every
  $m \in S_c \cap (P_c + s)$ and has fibre densities $1/2$ and $1/6$ along the Følner sequence
  $\Phi_N = [1, 4^N]$ (`prop_examples_4k`, `thm_q510_4k`).
* The square-block construction `exampleBlocksSet` satisfies $m < (2 |s| + 1)^2$ for every
  $m \in S'_c \cap (P'_c + s)$ and has natural density $1/4$ on every fibre along $\Phi_N = [1, N]$
  (`prop_examples_blocks`, `thm_q510_blocks`, `thm_q510_negative`).

## Main declarations

* `Papers.arxiv_2610_39637.rowFibre`, `Papers.arxiv_2610_39637.ContainsOrderedPairTranslate`,
  `Papers.arxiv_2610_39637.shiftInterNat`, `Papers.arxiv_2610_39637.fibre_eq_left`,
  `Papers.arxiv_2610_39637.fibre_eq_right`, `Papers.arxiv_2610_39637.lem_criterion`:
  row fibres $A_n$, shifted ordered-pair configurations, and the disjoint-row avoidance criterion.
* `Papers.arxiv_2610_39637.IsPosNatFolnerSeq`, `Papers.arxiv_2610_39637.folnerLowerDensity`,
  `Papers.arxiv_2610_39637.HasFolnerDensity`:
  Følner sequences in $\mathbb{N}_{>0}$, lower Følner density, and existence of asymptotic density
  along a sequence of finite sets.
* `Papers.arxiv_2610_39637.scale4kRowZero`, `Papers.arxiv_2610_39637.scale4kRowOne`,
  `Papers.arxiv_2610_39637.scale4kColZero`, `Papers.arxiv_2610_39637.scale4kColOne`,
  `Papers.arxiv_2610_39637.example4kSet`, `Papers.arxiv_2610_39637.prop_examples_4k`,
  `Papers.arxiv_2610_39637.thm_q510_4k`:
  scale-$4^k$ example, $15|s|$ shift-intersection bound, and fibre densities $1/2$ and $1/6$ along
  $[1, 4^N]$.
* `Papers.arxiv_2610_39637.sqBlocksRow`, `Papers.arxiv_2610_39637.sqBlocksCol`,
  `Papers.arxiv_2610_39637.exampleBlocksSet`, `Papers.arxiv_2610_39637.prop_examples_blocks`,
  `Papers.arxiv_2610_39637.thm_q510_blocks`, `Papers.arxiv_2610_39637.thm_q510_negative`:
  square-block example, $(2|s| + 1)^2$ shift-intersection bound, natural density $1/4$ on every
  fibre, and the negative answer to Question 5.10.

## Source correspondence

* `sections/groups.tex`:
  * Subsection 4.1 (lines 297–316): `rowFibre`, `ContainsOrderedPairTranslate`,
    `IsPosNatFolnerSeq`, `folnerLowerDensity`, `HasFolnerDensity`.
  * Lemma 4.1 (lines 333–354): `fibre_eq_left`, `fibre_eq_right`,
    `lem_criterion`.
  * Example 4.2 (lines 358–371): `scale4kRowZero`, `scale4kRowOne`, `scale4kColZero`,
    `scale4kColOne`, `example4kSet`, `scale4kRow_partition`.
  * Example 4.3 (lines 373–383): `sqBlocksRow`, `sqBlocksCol`,
    `exampleBlocksSet`, `sqBlocksRow_partition`, `mem_sqBlocksCol_iff_int`.
  * Proposition 4.4(i)–(ii) (lines 385–433): `prop_examples_4k`,
    `prop_examples_blocks`.
  * Theorem 4.5 (lines 435–445): `thm_q510_4k`, `thm_q510_blocks`,
    `thm_q510_negative`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Pointwise Topology

namespace Papers.arxiv_2610_39637

/-! ### Subsection 4.1 & 4.2: Row fibres, ordered-pair translates, and avoidance criterion -/

/-- The row fibre $A_n = \{m \in \mathbb{N} : (n, m) \in A\}$ of $A \subseteq \mathbb{N}^2$ over
$n$. -/
@[expose]
def rowFibre (A : Set (ℕ × ℕ)) (n : ℕ) : Set ℕ :=
  {m : ℕ | (n, m) ∈ A}

theorem rowFibre_def (A : Set (ℕ × ℕ)) (n : ℕ) :
    rowFibre A n = {m : ℕ | (n, m) ∈ A} :=
  rfl

@[simp, grind =]
lemma mem_rowFibre_iff {A : Set (ℕ × ℕ)} {n m : ℕ} :
    m ∈ rowFibre A n ↔ (n, m) ∈ A :=
  Iff.rfl

/-- Containment of the shifted ordered-pair configuration: for all $b_1, b_2 \in B$ with
$b_1 < b_2$, the integer point $(b_1 + t_1, b_2 + t_2)$ belongs to $A \subseteq \mathbb{N}^2$. -/
@[expose]
def ContainsOrderedPairTranslate (A : Set (ℕ × ℕ)) (B : Set ℕ) (t : ℤ × ℤ) : Prop :=
  ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ < b₂ →
    ∃ p ∈ A, (p.1 : ℤ) = (b₁ : ℤ) + t.1 ∧ (p.2 : ℤ) = (b₂ : ℤ) + t.2

theorem containsOrderedPairTranslate_def (A : Set (ℕ × ℕ)) (B : Set ℕ) (t : ℤ × ℤ) :
    ContainsOrderedPairTranslate A B t =
      (∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ < b₂ →
        ∃ p ∈ A, (p.1 : ℤ) = (b₁ : ℤ) + t.1 ∧ (p.2 : ℤ) = (b₂ : ℤ) + t.2) :=
  rfl

@[grind =]
lemma containsOrderedPairTranslate_iff {A : Set (ℕ × ℕ)} {B : Set ℕ} {t : ℤ × ℤ} :
    ContainsOrderedPairTranslate A B t ↔
      ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ < b₂ →
        ∃ p ∈ A, (p.1 : ℤ) = (b₁ : ℤ) + t.1 ∧ (p.2 : ℤ) = (b₂ : ℤ) + t.2 :=
  Iff.rfl

/-- For nonnegative integer shifts $t = (t_1, t_2) \in \mathbb{N}^2$,
`ContainsOrderedPairTranslate` reduces directly to $(b_1 + t_1, b_2 + t_2) \in A$. -/
@[simp]
theorem containsOrderedPairTranslate_natCast_iff {A : Set (ℕ × ℕ)} {B : Set ℕ} {t₁ t₂ : ℕ} :
    ContainsOrderedPairTranslate A B ((t₁ : ℤ), (t₂ : ℤ)) ↔
      ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ < b₂ → (b₁ + t₁, b₂ + t₂) ∈ A := by
  constructor
  · intro h b₁ hb₁ b₂ hb₂ hlt
    obtain ⟨⟨p₁, p₂⟩, hpA, hp₁, hp₂⟩ := h b₁ hb₁ b₂ hb₂ hlt
    have heq₁ : p₁ = b₁ + t₁ := by omega
    have heq₂ : p₂ = b₂ + t₂ := by omega
    rwa [heq₁, heq₂] at hpA
  · intro h b₁ hb₁ b₂ hb₂ hlt
    exact ⟨(b₁ + t₁, b₂ + t₂), h b₁ hb₁ b₂ hb₂ hlt, by push_cast; rfl, by push_cast; rfl⟩

/-- The shifted intersection $S \cap (P + s) = \{m \in S : \exists g \in P,\; m = g + s\}$ in
$\mathbb{N}$ for an integer shift $s \in \mathbb{Z}$. -/
@[expose]
def shiftInterNat (S P : Set ℕ) (s : ℤ) : Set ℕ :=
  {m : ℕ | m ∈ S ∧ ∃ g ∈ P, (m : ℤ) = (g : ℤ) + s}

theorem shiftInterNat_def (S P : Set ℕ) (s : ℤ) :
    shiftInterNat S P s = {m : ℕ | m ∈ S ∧ ∃ g ∈ P, (m : ℤ) = (g : ℤ) + s} :=
  rfl

@[simp, grind =]
lemma mem_shiftInterNat_iff {S P : Set ℕ} {s : ℤ} {m : ℕ} :
    m ∈ shiftInterNat S P s ↔ m ∈ S ∧ ∃ g ∈ P, (m : ℤ) = (g : ℤ) + s :=
  Iff.rfl

private lemma shiftInterNat_infinite_of_config {A : Set (ℕ × ℕ)} {P S : Set ℕ}
    (hA : ∀ n ∈ P, ∀ m, (n, m) ∈ A → m ∈ S) {B : Set ℕ} (hB : B.Infinite) {t : ℤ × ℤ}
    (hBP : ∀ b ∈ B, ∃ g ∈ P, (g : ℤ) = (b : ℤ) + t.1)
    (hc : ContainsOrderedPairTranslate A B t) :
    (shiftInterNat S P (t.2 - t.1)).Infinite := by
  obtain ⟨b₀, hb₀⟩ := hB.nonempty
  have hB' : (B \ Set.Iic b₀).Infinite := hB.sdiff (Set.finite_Iic b₀)
  let φ : ℕ → ℕ := fun b ↦ ((b : ℤ) + t.2).toNat
  have key : ∀ b ∈ B \ Set.Iic b₀,
      0 ≤ (b : ℤ) + t.2 ∧ φ b ∈ shiftInterNat S P (t.2 - t.1) := by
    rintro b ⟨hb, hb'⟩
    simp only [Set.mem_Iic, not_le] at hb'
    obtain ⟨p, hpA, hp1, hp2⟩ := hc b₀ hb₀ b hb hb'
    obtain ⟨g₀, hg₀, hg₀'⟩ := hBP b₀ hb₀
    obtain ⟨g, hg, hg'⟩ := hBP b hb
    have hp1' : p.1 = g₀ := by omega
    have hpS : p.2 ∈ S := hA g₀ hg₀ p.2 (by rwa [← hp1'])
    have hφ : φ b = p.2 := by dsimp [φ]; omega
    refine ⟨by omega, ?_⟩
    rw [hφ]
    exact ⟨hpS, g, hg, by omega⟩
  have hinj : Set.InjOn φ (B \ Set.Iic b₀) := fun b hb b' hb' h ↦ by
    have h1 := (key b hb).1
    have h2 := (key b' hb').1
    dsimp [φ] at h
    omega
  refine (hB'.image hinj).mono ?_
  rintro _ ⟨b, hb, rfl⟩
  exact (key b hb).2

/-- If $P_0$ and $P_1$ are disjoint, the row fibre of $(P_0 \times S_0) \cup (P_1 \times S_1)$ over
any $n \in P_0$ equals $S_0$. -/
theorem fibre_eq_left {P₀ P₁ S₀ S₁ : Set ℕ} (hd : Disjoint P₀ P₁) {n : ℕ} (hn : n ∈ P₀) :
    rowFibre (P₀ ×ˢ S₀ ∪ P₁ ×ˢ S₁) n = S₀ := by
  ext m
  simp only [mem_rowFibre_iff, Set.mem_union, Set.mem_prod]
  exact ⟨by rintro (⟨-, hm⟩ | ⟨hn₁, -⟩); · exact hm
            · exact absurd hn₁ (Set.disjoint_left.mp hd hn),
    fun hm ↦ Or.inl ⟨hn, hm⟩⟩

/-- If $P_0$ and $P_1$ are disjoint, the row fibre of $(P_0 \times S_0) \cup (P_1 \times S_1)$ over
any $n \in P_1$ equals $S_1$. -/
theorem fibre_eq_right {P₀ P₁ S₀ S₁ : Set ℕ} (hd : Disjoint P₀ P₁) {n : ℕ} (hn : n ∈ P₁) :
    rowFibre (P₀ ×ˢ S₀ ∪ P₁ ×ˢ S₁) n = S₁ := by
  rw [Set.union_comm]
  exact fibre_eq_left hd.symm hn

/-- **Row-Partition Avoidance Criterion**: if $P_0, P_1 \subseteq \mathbb{N}$ are disjoint and
$S_c \cap (P_c + s)$ is finite for every $s \in \mathbb{Z}$ and $c \in \{0, 1\}$, then
$A = (P_0 \times S_0) \cup (P_1 \times S_1)$ has fibres $A_n = S_0$ for $n \in P_0$ and
$A_n = S_1$ for $n \in P_1$, and there exist no infinite $B \subseteq \mathbb{N}$ and
$t \in \mathbb{Z}^2$ such that $(b_1 + t_1, b_2 + t_2) \in A$ for all $b_1 < b_2$ in $B$. -/
theorem lem_criterion {P₀ P₁ S₀ S₁ : Set ℕ} (hd : Disjoint P₀ P₁)
    (h₀ : ∀ s : ℤ, (shiftInterNat S₀ P₀ s).Finite)
    (h₁ : ∀ s : ℤ, (shiftInterNat S₁ P₁ s).Finite) :
    (∀ n ∈ P₀, rowFibre (P₀ ×ˢ S₀ ∪ P₁ ×ˢ S₁) n = S₀) ∧
      (∀ n ∈ P₁, rowFibre (P₀ ×ˢ S₀ ∪ P₁ ×ˢ S₁) n = S₁) ∧
      ¬ ∃ (B : Set ℕ) (t : ℤ × ℤ),
        B.Infinite ∧ ContainsOrderedPairTranslate (P₀ ×ˢ S₀ ∪ P₁ ×ˢ S₁) B t := by
  refine ⟨fun n hn ↦ fibre_eq_left hd hn, fun n hn ↦ fibre_eq_right hd hn, ?_⟩
  rintro ⟨B, t, hB, hc⟩
  set A := P₀ ×ˢ S₀ ∪ P₁ ×ˢ S₁
  let B₀ := {b ∈ B | ∃ g ∈ P₀, (g : ℤ) = (b : ℤ) + t.1}
  let B₁ := {b ∈ B | ∃ g ∈ P₁, (g : ℤ) = (b : ℤ) + t.1}
  have hcover : B ⊆ B₀ ∪ B₁ := fun b hb ↦ by
    obtain ⟨b', hb', hbb'⟩ := hB.exists_gt b
    obtain ⟨p, hpA, hp1, -⟩ := hc b hb b' hb' hbb'
    rcases hpA with ⟨hp, -⟩ | ⟨hp, -⟩
    · exact Or.inl ⟨hb, p.1, hp, hp1⟩
    · exact Or.inr ⟨hb, p.1, hp, hp1⟩
  have hsub : ∀ B' ⊆ B, ContainsOrderedPairTranslate A B' t :=
    fun B' hB' b₁ hb₁ b₂ hb₂ hlt ↦ hc b₁ (hB' hb₁) b₂ (hB' hb₂) hlt
  rcases Set.infinite_union.mp (hB.mono hcover) with hB₀ | hB₁
  · refine shiftInterNat_infinite_of_config (A := A) (P := P₀) (S := S₀) ?_ hB₀
      (fun _ hb ↦ hb.2) (hsub B₀ fun _ hb ↦ hb.1) (h₀ _)
    intro n hn m hm
    rw [← fibre_eq_left (S₀ := S₀) (S₁ := S₁) hd hn]
    exact hm
  · refine shiftInterNat_infinite_of_config (A := A) (P := P₁) (S := S₁) ?_ hB₁
      (fun _ hb ↦ hb.2) (hsub B₁ fun _ hb ↦ hb.1) (h₁ _)
    intro n hn m hm
    rw [← fibre_eq_right (S₀ := S₀) (S₁ := S₁) hd hn]
    exact hm

/-! ### Densities along Følner sequences in `ℕ_{>0}` and general finite-set sequences -/

/-- A Følner sequence in $\mathbb{N}_{>0} = \{1, 2, \dots\}$: a sequence $\Phi$ of finite subsets
of `posNatSet` such that $|(\Phi_N + t) \cap \Phi_N| / |\Phi_N| \to 1$ for every $t \in
\mathbb{N}$. -/
@[expose]
def IsPosNatFolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N : ℕ, (Φ N : Set ℕ) ⊆ posNatSet) ∧
    ∀ t : ℕ, Tendsto (fun N : ℕ ↦
      ((((Φ N).image (· + t) ∩ Φ N).card : ℝ) / ((Φ N).card : ℝ)))
      atTop (𝓝 1)

theorem isPosNatFolnerSeq_def (Φ : ℕ → Finset ℕ) :
    IsPosNatFolnerSeq Φ =
      ((∀ N : ℕ, (Φ N : Set ℕ) ⊆ posNatSet) ∧
        ∀ t : ℕ, Tendsto (fun N : ℕ ↦
          ((((Φ N).image (· + t) ∩ Φ N).card : ℝ) / ((Φ N).card : ℝ)))
          atTop (𝓝 1)) :=
  rfl

@[grind =]
lemma isPosNatFolnerSeq_iff {Φ : ℕ → Finset ℕ} :
    IsPosNatFolnerSeq Φ ↔
      (∀ N : ℕ, (Φ N : Set ℕ) ⊆ posNatSet) ∧
        ∀ t : ℕ, Tendsto (fun N : ℕ ↦
          ((((Φ N).image (· + t) ∩ Φ N).card : ℝ) / ((Φ N).card : ℝ)))
          atTop (𝓝 1) :=
  Iff.rfl

/-- Lower density $\underline{d}_\Phi(S) = \liminf_{N \to \infty} |S \cap \Phi_N| / |\Phi_N|$ of a
set $S$ along a sequence $\Phi : \mathbb{N} \to \mathrm{Finset}\, \alpha$. -/
@[expose]
noncomputable def folnerLowerDensity {α : Type*} (Φ : ℕ → Finset α) (S : Set α) : ℝ :=
  Filter.liminf (fun N : ℕ ↦ AddCommGroup.folnerRelDensity (Φ N) S) Filter.atTop

theorem folnerLowerDensity_def {α : Type*} (Φ : ℕ → Finset α) (S : Set α) :
    folnerLowerDensity Φ S =
      Filter.liminf (fun N : ℕ ↦ AddCommGroup.folnerRelDensity (Φ N) S) Filter.atTop :=
  rfl

/-- Existence of asymptotic density $d_\Phi(S) = \delta$ along $\Phi$: the relative densities
$|S \cap \Phi_N| / |\Phi_N|$ (`AddCommGroup.folnerRelDensity (Φ N) S`) converge to $\delta$. -/
@[expose]
def HasFolnerDensity {α : Type*} (Φ : ℕ → Finset α) (S : Set α) (δ : ℝ) : Prop :=
  Tendsto (fun N : ℕ ↦ AddCommGroup.folnerRelDensity (Φ N) S) atTop (𝓝 δ)

theorem hasFolnerDensity_def {α : Type*} (Φ : ℕ → Finset α) (S : Set α) (δ : ℝ) :
    HasFolnerDensity Φ S δ =
      Tendsto (fun N : ℕ ↦ AddCommGroup.folnerRelDensity (Φ N) S) atTop (𝓝 δ) :=
  rfl

@[grind =]
lemma hasFolnerDensity_iff {α : Type*} {Φ : ℕ → Finset α} {S : Set α} {δ : ℝ} :
    HasFolnerDensity Φ S δ ↔
      Tendsto (fun N : ℕ ↦ AddCommGroup.folnerRelDensity (Φ N) S) atTop (𝓝 δ) :=
  Iff.rfl

/-- When $d_\Phi(S) = \delta$, both $\overline{d}_\Phi(S)$ and $\underline{d}_\Phi(S)$ equal
$\delta$. -/
theorem HasFolnerDensity.upper_and_lower_eq {α : Type*} {Φ : ℕ → Finset α} {S : Set α} {δ : ℝ}
    (h : HasFolnerDensity Φ S δ) :
    AddCommGroup.folnerUpperDensity Φ S = δ ∧ folnerLowerDensity Φ S = δ :=
  ⟨AddCommGroup.folnerUpperDensity_eq_of_tendsto h, h.liminf_eq⟩

/-- Any interval family $\Phi_N = [1, M_N]$ with $M_N \to \infty$ is a Følner sequence in
$\mathbb{N}_{>0}$. -/
theorem isPosNatFolnerSeq_Icc {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) :
    IsPosNatFolnerSeq (fun N ↦ Finset.Icc 1 (M N)) := by
  refine ⟨fun N x hx ↦ (Finset.mem_Icc.mp hx).1, fun t ↦ ?_⟩
  have hM' : Tendsto (fun N : ℕ ↦ ((M N : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hM
  have hlim : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (t : ℝ) / (M N : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (t : ℝ))).div_atTop hM')
  refine hlim.congr' ?_
  filter_upwards [tendsto_atTop.mp hM (t + 1)] with N hN
  have himg : (Finset.Icc 1 (M N)).image (· + t) ∩ Finset.Icc 1 (M N) =
      Finset.Icc (1 + t) (M N) := by
    rw [Finset.image_add_right_Icc]
    ext x
    simp only [Finset.mem_inter, Finset.mem_Icc]
    omega
  rw [himg, Nat.card_Icc, Nat.card_Icc]
  have hp : (0 : ℝ) < (M N : ℝ) := by exact_mod_cast (show 0 < M N by omega)
  rw [show M N + 1 - (1 + t) = M N - t by omega, show M N + 1 - 1 = M N by omega,
    Nat.cast_sub (by omega)]
  field_simp

/-! ### Subsection 4.3, Example 1: Scale `4^k` (`example4kSet`) -/

/-- Row class $P_0 = \bigcup_{k \ge 0} [4^k, 2 \cdot 4^k)$ at scale $4^k$. -/
@[expose]
def scale4kRowZero : Set ℕ :=
  {n : ℕ | ∃ k : ℕ, 4 ^ k ≤ n ∧ n < 2 * 4 ^ k}

theorem scale4kRowZero_def :
    scale4kRowZero = {n : ℕ | ∃ k : ℕ, 4 ^ k ≤ n ∧ n < 2 * 4 ^ k} :=
  rfl

@[simp, grind =]
lemma mem_scale4kRowZero_iff {n : ℕ} :
    n ∈ scale4kRowZero ↔ ∃ k : ℕ, 4 ^ k ≤ n ∧ n < 2 * 4 ^ k :=
  Iff.rfl

/-- Row class $P_1 = \bigcup_{k \ge 0} [2 \cdot 4^k, 4^{k + 1})$ at scale $4^k$. -/
@[expose]
def scale4kRowOne : Set ℕ :=
  {n : ℕ | ∃ k : ℕ, 2 * 4 ^ k ≤ n ∧ n < 4 ^ (k + 1)}

theorem scale4kRowOne_def :
    scale4kRowOne = {n : ℕ | ∃ k : ℕ, 2 * 4 ^ k ≤ n ∧ n < 4 ^ (k + 1)} :=
  rfl

@[simp, grind =]
lemma mem_scale4kRowOne_iff {n : ℕ} :
    n ∈ scale4kRowOne ↔ ∃ k : ℕ, 2 * 4 ^ k ≤ n ∧ n < 4 ^ (k + 1) :=
  Iff.rfl

/-- Column set $S_0 = \bigcup_{k \ge 1} [9 \cdot 4^{k - 1}, 15 \cdot 4^{k - 1})$ at scale $4^k$. -/
@[expose]
def scale4kColZero : Set ℕ :=
  {m : ℕ | ∃ k ∈ posNatSet, 9 * 4 ^ (k - 1) ≤ m ∧ m < 15 * 4 ^ (k - 1)}

theorem scale4kColZero_def :
    scale4kColZero = {m : ℕ | ∃ k ∈ posNatSet, 9 * 4 ^ (k - 1) ≤ m ∧ m < 15 * 4 ^ (k - 1)} :=
  rfl

@[simp, grind =]
lemma mem_scale4kColZero_iff {m : ℕ} :
    m ∈ scale4kColZero ↔ ∃ k ∈ posNatSet, 9 * 4 ^ (k - 1) ≤ m ∧ m < 15 * 4 ^ (k - 1) :=
  Iff.rfl

/-- Column set $S_1 = \bigcup_{k \ge 1} [5 \cdot 4^{k - 1}, 7 \cdot 4^{k - 1})$ at scale $4^k$. -/
@[expose]
def scale4kColOne : Set ℕ :=
  {m : ℕ | ∃ k ∈ posNatSet, 5 * 4 ^ (k - 1) ≤ m ∧ m < 7 * 4 ^ (k - 1)}

theorem scale4kColOne_def :
    scale4kColOne = {m : ℕ | ∃ k ∈ posNatSet, 5 * 4 ^ (k - 1) ≤ m ∧ m < 7 * 4 ^ (k - 1)} :=
  rfl

@[simp, grind =]
lemma mem_scale4kColOne_iff {m : ℕ} :
    m ∈ scale4kColOne ↔ ∃ k ∈ posNatSet, 5 * 4 ^ (k - 1) ≤ m ∧ m < 7 * 4 ^ (k - 1) :=
  Iff.rfl

/-- The scale-$4^k$ counterexample set $A = (P_0 \times S_0) \cup (P_1 \times S_1) \subseteq
\mathbb{N}_{>0}^2$. -/
@[expose]
def example4kSet : Set (ℕ × ℕ) :=
  scale4kRowZero ×ˢ scale4kColZero ∪ scale4kRowOne ×ˢ scale4kColOne

theorem example4kSet_def :
    example4kSet = scale4kRowZero ×ˢ scale4kColZero ∪ scale4kRowOne ×ˢ scale4kColOne :=
  rfl

private lemma pow4_dichotomy (j k : ℕ) : 4 ^ k ≤ 4 ^ j ∨ 4 * 4 ^ j ≤ 4 ^ k := by
  rcases le_or_gt k j with h | h
  · exact Or.inl (Nat.pow_le_pow_right (by norm_num) h)
  · right
    calc 4 * 4 ^ j = 4 ^ (j + 1) := by ring
      _ ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) h

/-- $P_0$ (`scale4kRowZero`) and $P_1$ (`scale4kRowOne`) form a disjoint partition of
$\mathbb{N}_{>0}$ (`posNatSet`). -/
theorem scale4kRow_partition :
    Disjoint scale4kRowZero scale4kRowOne ∧ scale4kRowZero ∪ scale4kRowOne = posNatSet := by
  refine ⟨Set.disjoint_left.mpr ?_, Set.Subset.antisymm ?_ ?_⟩
  · rintro n ⟨k, hk1, hk2⟩ ⟨k', hk1', hk2'⟩
    have h4 : 4 ^ (k' + 1) = 4 * 4 ^ k' := by ring
    rcases pow4_dichotomy k' k with h | h <;> omega
  · rintro n (⟨k, hk1, -⟩ | ⟨k, hk1, -⟩)
    · exact (Nat.one_le_pow k 4 (by norm_num)).trans hk1
    · have := Nat.one_le_pow k 4 (by norm_num)
      exact (by omega : 1 ≤ n)
  · intro n hn
    rw [mem_posNatSet_iff] at hn
    have h1 := Nat.pow_log_le_self 4 (by omega : n ≠ 0)
    have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) n
    rcases lt_or_ge n (2 * 4 ^ Nat.log 4 n) with h | h
    · exact Or.inl ⟨Nat.log 4 n, h1, h⟩
    · exact Or.inr ⟨Nat.log 4 n, h, h2⟩

private lemma shiftInter_scale4k_zero_lt {s : ℤ} {m : ℕ}
    (hm : m ∈ shiftInterNat scale4kColZero scale4kRowZero s) : (m : ℤ) < 15 * |s| := by
  obtain ⟨⟨k₀, hk₀, hj1, hj2⟩, g, ⟨k, hk1, hk2⟩, hmg⟩ := hm
  set j := k₀ - 1
  have h16 : 4 ^ (j + 1) = 4 * 4 ^ j := by ring
  have hc : 4 ^ k ≤ 4 * 4 ^ j ∨ 16 * 4 ^ j ≤ 4 ^ k := by
    rcases pow4_dichotomy (j + 1) k with h | h
    · exact Or.inl (h16 ▸ h)
    · right; rw [h16] at h; omega
  generalize 4 ^ j = X at *
  generalize 4 ^ k = Y at *
  rcases abs_cases s with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega

private lemma shiftInter_scale4k_one_lt {s : ℤ} {m : ℕ}
    (hm : m ∈ shiftInterNat scale4kColOne scale4kRowOne s) : (m : ℤ) < 15 * |s| := by
  obtain ⟨⟨k₀, hk₀, hj1, hj2⟩, g, ⟨k, hk1, hk2⟩, hmg⟩ := hm
  set j := k₀ - 1
  have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
  have hc := pow4_dichotomy j k
  generalize 4 ^ j = X at *
  generalize 4 ^ (k + 1) = Z at *
  generalize 4 ^ k = Y at *
  rcases abs_cases s with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega

private lemma finite_of_natCast_lt {T : Set ℕ} (c : ℤ) (h : ∀ m ∈ T, (m : ℤ) < c) : T.Finite :=
  (Set.finite_lt_nat c.toNat).subset fun m hm ↦ by
    have hm_lt := h m hm
    simp only [Set.mem_ofPred_eq]
    omega

private def block4 (a b : ℕ) : Set ℕ :=
  {m : ℕ | ∃ j : ℕ, a * 4 ^ j ≤ m ∧ m < b * 4 ^ j}

private lemma scale4kColZero_eq_block4 : scale4kColZero = block4 9 15 := by
  ext m
  simp only [mem_scale4kColZero_iff, block4, mem_posNatSet_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨k, _, h1, h2⟩ ↦ ⟨k - 1, h1, h2⟩,
    fun ⟨j, h1, h2⟩ ↦ ⟨j + 1, by omega, h1, h2⟩⟩

private lemma scale4kColOne_eq_block4 : scale4kColOne = block4 5 7 := by
  ext m
  simp only [mem_scale4kColOne_iff, block4, mem_posNatSet_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨k, _, h1, h2⟩ ↦ ⟨k - 1, h1, h2⟩,
    fun ⟨j, h1, h2⟩ ↦ ⟨j + 1, by omega, h1, h2⟩⟩

private lemma block4_filter_Ioc {a b : ℕ} (ha : 4 < a) (hb : b ≤ 16)
    [DecidablePred (· ∈ block4 a b)] (N : ℕ) :
    (Finset.Ioc (4 ^ (N + 1)) (4 ^ (N + 2))).filter (· ∈ block4 a b) =
      Finset.Ico (a * 4 ^ N) (b * 4 ^ N) := by
  have e1 : 4 ^ (N + 1) = 4 * 4 ^ N := by ring
  have e2 : 4 ^ (N + 2) = 16 * 4 ^ N := by ring
  have haN := Nat.mul_le_mul_right (4 ^ N) (show 5 ≤ a by omega)
  have hbN := Nat.mul_le_mul_right (4 ^ N) hb
  ext m
  rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico]
  simp only [block4, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, j, hj1, hj2⟩
    rcases lt_trichotomy j N with h | rfl | h
    · have hp : 4 * 4 ^ j ≤ 4 ^ N := by
        calc 4 * 4 ^ j = 4 ^ (j + 1) := by ring
          _ ≤ 4 ^ N := Nat.pow_le_pow_right (by norm_num) h
      have := Nat.mul_le_mul_right (4 ^ j) hb
      omega
    · exact ⟨hj1, hj2⟩
    · have hp : 4 * 4 ^ N ≤ 4 ^ j := by
        calc 4 * 4 ^ N = 4 ^ (N + 1) := by ring
          _ ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) h
      have := Nat.mul_le_mul_right (4 ^ j) (show 5 ≤ a by omega)
      omega
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by omega, by omega⟩, N, h1, h2⟩

private lemma block4_small {a b : ℕ} (ha : 4 < a) {m : ℕ} (hm : m ≤ 4) : m ∉ block4 a b := by
  rintro ⟨j, hj, -⟩
  have h1 : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by norm_num)
  have := Nat.mul_le_mul_left a h1
  omega

private lemma card_block4 {a b : ℕ} (ha : 4 < a) (hb : b ≤ 16) [DecidablePred (· ∈ block4 a b)]
    (N : ℕ) :
    3 * ((Finset.Icc 1 (4 ^ (N + 1))).filter (· ∈ block4 a b)).card + (b - a) =
      (b - a) * 4 ^ N := by
  induction N with
  | zero =>
    have h0 : ((Finset.Icc 1 (4 ^ (0 + 1))).filter (· ∈ block4 a b)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m hm
      exact block4_small ha (by simpa using (Finset.mem_Icc.mp hm).2)
    rw [h0]
    simp
  | succ N ih =>
    have hsplit : Finset.Icc 1 (4 ^ (N + 1 + 1)) =
        Finset.Icc 1 (4 ^ (N + 1)) ∪ Finset.Ioc (4 ^ (N + 1)) (4 ^ (N + 2)) := by
      rw [show N + 1 + 1 = N + 2 from rfl]
      have h1 : 1 ≤ 4 ^ (N + 1) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 4 ^ (N + 1) ≤ 4 ^ (N + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      generalize 4 ^ (N + 1) = A at *
      generalize 4 ^ (N + 2) = B at *
      omega
    have hdisj : Disjoint ((Finset.Icc 1 (4 ^ (N + 1))).filter (· ∈ block4 a b))
        ((Finset.Ioc (4 ^ (N + 1)) (4 ^ (N + 2))).filter (· ∈ block4 a b)) := by
      refine Finset.disjoint_filter_filter (Finset.disjoint_left.mpr fun x hx hx' ↦ ?_)
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx hx'
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj,
      block4_filter_Ioc ha hb N, Nat.card_Ico]
    have e1 : 4 ^ (N + 1) = 4 * 4 ^ N := by ring
    rw [e1, ← Nat.sub_mul]
    rw [e1] at ih
    nlinarith

private lemma hasFolnerDensity_block4 {a b : ℕ} (ha : 4 < a) (hb : b ≤ 16) :
    HasFolnerDensity (fun N ↦ Finset.Icc 1 (4 ^ N)) (block4 a b) (((b - a : ℕ) : ℝ) / 12) := by
  classical
  rw [hasFolnerDensity_iff, ← Filter.tendsto_add_atTop_iff_nat 1]
  have hlim : Tendsto (fun N : ℕ ↦ (((b - a : ℕ) : ℝ) / 12) * (1 - (1 / 4 : ℝ) ^ N))
      atTop (𝓝 (((b - a : ℕ) : ℝ) / 12)) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
    simpa using (tendsto_const_nhds (x := ((b - a : ℕ) : ℝ) / 12)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hp)
  refine hlim.congr fun N ↦ ?_
  rw [AddCommGroup.folnerRelDensity_eq_card_filter_div, Nat.card_Icc, Nat.add_sub_cancel]
  have h := card_block4 ha hb N
  set f := ((Finset.Icc 1 (4 ^ (N + 1))).filter (· ∈ block4 a b)).card
  set d := b - a
  have h' : (3 : ℝ) * (f : ℝ) + (d : ℝ) = (d : ℝ) * (4 : ℝ) ^ N := by exact_mod_cast h
  have hp : (0 : ℝ) < (4 : ℝ) ^ N := by positivity
  push_cast
  rw [div_pow, one_pow, pow_succ]
  field_simp
  linear_combination (-4 : ℝ) * h'

/-- Properties of the scale-$4^k$ construction `example4kSet`:
* every element of $S_c \cap (P_c + s)$ is strictly smaller than $15 |s|$;
* $\Phi_N = [1, 4^N]$ is a Følner sequence in $\mathbb{N}_{>0}$ along which $S_0$ has density
  $1/2$ and $S_1$ has density $1/6$;
* every row fibre $A_n$ ($n \ge 1$) has density $1/2$ (if $n \in P_0$) or $1/6$ (if $n \in P_1$)
  along $\Phi$, and $\liminf_{n \to \infty} d_\Phi(A_n) \ge 1/6 > 0$. -/
theorem prop_examples_4k :
    (∀ (s : ℤ) (m : ℕ), m ∈ shiftInterNat scale4kColZero scale4kRowZero s →
      (m : ℤ) < 15 * |s|) ∧
      (∀ (s : ℤ) (m : ℕ), m ∈ shiftInterNat scale4kColOne scale4kRowOne s →
        (m : ℤ) < 15 * |s|) ∧
      IsPosNatFolnerSeq (fun N ↦ Finset.Icc 1 (4 ^ N)) ∧
      HasFolnerDensity (fun N ↦ Finset.Icc 1 (4 ^ N)) scale4kColZero (1 / 2) ∧
      HasFolnerDensity (fun N ↦ Finset.Icc 1 (4 ^ N)) scale4kColOne (1 / 6) ∧
      (∀ n ∈ posNatSet,
        (n ∈ scale4kRowZero ∧
          HasFolnerDensity (fun N ↦ Finset.Icc 1 (4 ^ N)) (rowFibre example4kSet n) (1 / 2)) ∨
        (n ∈ scale4kRowOne ∧
          HasFolnerDensity (fun N ↦ Finset.Icc 1 (4 ^ N)) (rowFibre example4kSet n) (1 / 6))) ∧
      0 < Filter.liminf
        (fun n : ℕ ↦ folnerLowerDensity (fun N ↦ Finset.Icc 1 (4 ^ N)) (rowFibre example4kSet n))
        Filter.atTop := by
  have hd0 : HasFolnerDensity (fun N ↦ Finset.Icc 1 (4 ^ N)) scale4kColZero (1 / 2) := by
    rw [scale4kColZero_eq_block4]
    have h := hasFolnerDensity_block4 (a := 9) (b := 15) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hd1 : HasFolnerDensity (fun N ↦ Finset.Icc 1 (4 ^ N)) scale4kColOne (1 / 6) := by
    rw [scale4kColOne_eq_block4]
    have h := hasFolnerDensity_block4 (a := 5) (b := 7) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hpart := scale4kRow_partition
  have hfib : ∀ n ∈ posNatSet,
      (n ∈ scale4kRowZero ∧
        HasFolnerDensity (fun N ↦ Finset.Icc 1 (4 ^ N)) (rowFibre example4kSet n) (1 / 2)) ∨
      (n ∈ scale4kRowOne ∧
        HasFolnerDensity (fun N ↦ Finset.Icc 1 (4 ^ N)) (rowFibre example4kSet n) (1 / 6)) := by
    intro n hn
    rw [← hpart.2] at hn
    rcases hn with hn0 | hn1
    · left
      refine ⟨hn0, ?_⟩
      rw [example4kSet_def, fibre_eq_left hpart.1 hn0]
      exact hd0
    · right
      refine ⟨hn1, ?_⟩
      rw [example4kSet_def, fibre_eq_right hpart.1 hn1]
      exact hd1
  refine ⟨fun _ _ hm ↦ shiftInter_scale4k_zero_lt hm,
    fun _ _ hm ↦ shiftInter_scale4k_one_lt hm,
    isPosNatFolnerSeq_Icc (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 4)),
    hd0, hd1, hfib, ?_⟩
  have hle_six : ∀ᶠ n : ℕ in atTop, (1 / 6 : ℝ) ≤
      folnerLowerDensity (fun N ↦ Finset.Icc 1 (4 ^ N)) (rowFibre example4kSet n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rcases hfib n hn with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h.upper_and_lower_eq.2]; norm_num
    · rw [h.upper_and_lower_eq.2]
  have hle_one : ∀ᶠ n : ℕ in atTop,
      folnerLowerDensity (fun N ↦ Finset.Icc 1 (4 ^ N)) (rowFibre example4kSet n) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rcases hfib n hn with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h.upper_and_lower_eq.2]; norm_num
    · rw [h.upper_and_lower_eq.2]; norm_num
  have hcob : IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦
        folnerLowerDensity (fun N ↦ Finset.Icc 1 (4 ^ N)) (rowFibre example4kSet n)) :=
    IsCoboundedUnder.of_frequently_le hle_one.frequently
  have hliminf := le_liminf_of_le hcob hle_six
  linarith

/-! ### Subsection 4.3, Example 2: Square blocks (`exampleBlocksSet`) -/

/-- Row class $P'_c = \bigcup_{k \ge 1,\; k \equiv c \pmod 2} [k^2, (k + 1)^2)$ of the square-block
partition. -/
@[expose]
def sqBlocksRow (c : ℕ) : Set ℕ :=
  {n : ℕ | ∃ k ∈ posNatSet, k % 2 = c ∧ k ^ 2 ≤ n ∧ n < (k + 1) ^ 2}

theorem sqBlocksRow_def (c : ℕ) :
    sqBlocksRow c = {n : ℕ | ∃ k ∈ posNatSet, k % 2 = c ∧ k ^ 2 ≤ n ∧ n < (k + 1) ^ 2} :=
  rfl

@[simp, grind =]
lemma mem_sqBlocksRow_iff {c n : ℕ} :
    n ∈ sqBlocksRow c ↔ ∃ k ∈ posNatSet, k % 2 = c ∧ k ^ 2 ≤ n ∧ n < (k + 1) ^ 2 :=
  Iff.rfl

/-- Column set $S'_c = \{k^2 + r : k \ge 1,\; k \equiv 1 - c \pmod 2,\; k \le 2r < 3k\}$ consisting
of the middle halves of opposite-parity square blocks. -/
@[expose]
def sqBlocksCol (c : ℕ) : Set ℕ :=
  {m : ℕ | ∃ k ∈ posNatSet, k % 2 = 1 - c ∧
    ∃ r : ℕ, m = k ^ 2 + r ∧ k ≤ 2 * r ∧ 2 * r < 3 * k}

theorem sqBlocksCol_def (c : ℕ) :
    sqBlocksCol c =
      {m : ℕ | ∃ k ∈ posNatSet, k % 2 = 1 - c ∧
        ∃ r : ℕ, m = k ^ 2 + r ∧ k ≤ 2 * r ∧ 2 * r < 3 * k} :=
  rfl

@[simp, grind =]
lemma mem_sqBlocksCol_iff {c m : ℕ} :
    m ∈ sqBlocksCol c ↔
      ∃ k ∈ posNatSet, k % 2 = 1 - c ∧
        ∃ r : ℕ, m = k ^ 2 + r ∧ k ≤ 2 * r ∧ 2 * r < 3 * k :=
  Iff.rfl

/-- Equivalence of `sqBlocksCol c` with the integer-offset formulation
$\{k^2 + r : k \in \mathbb{N}_{>0},\; k \equiv 1 - c \pmod 2,\; r \in \mathbb{Z},\;
k \le 2r < 3k\}$. -/
theorem mem_sqBlocksCol_iff_int {c m : ℕ} :
    m ∈ sqBlocksCol c ↔
      ∃ k ∈ posNatSet, k % 2 = 1 - c ∧
        ∃ r : ℤ, (m : ℤ) = (k : ℤ) ^ 2 + r ∧ (k : ℤ) ≤ 2 * r ∧ 2 * r < 3 * (k : ℤ) := by
  constructor
  · rintro ⟨k, hk, hpar, r, rfl, hr1, hr2⟩
    exact ⟨k, hk, hpar, (r : ℤ), by push_cast; rfl, by exact_mod_cast hr1, by exact_mod_cast hr2⟩
  · rintro ⟨k, hk, hpar, r, hm, hr1, hr2⟩
    rw [mem_posNatSet_iff] at hk
    rw [← Nat.cast_pow] at hm
    have hr_nonneg : 0 ≤ r := by omega
    refine ⟨k, hk, hpar, r.toNat, ?_, ?_, ?_⟩ <;> omega

/-- The square-block counterexample set $A' = (P'_0 \times S'_0) \cup (P'_1 \times S'_1) \subseteq
\mathbb{N}_{>0}^2$. -/
@[expose]
def exampleBlocksSet : Set (ℕ × ℕ) :=
  sqBlocksRow 0 ×ˢ sqBlocksCol 0 ∪ sqBlocksRow 1 ×ˢ sqBlocksCol 1

theorem exampleBlocksSet_def :
    exampleBlocksSet = sqBlocksRow 0 ×ˢ sqBlocksCol 0 ∪ sqBlocksRow 1 ×ˢ sqBlocksCol 1 :=
  rfl

private lemma zero_not_mem_sqBlocksCol (c : ℕ) : 0 ∉ sqBlocksCol c := by
  rintro ⟨k, hk, -, r, hm, -⟩
  rw [mem_posNatSet_iff] at hk
  have := Nat.one_le_pow 2 k hk
  omega

private lemma sq_block_unique {k K x : ℕ} (h1 : k ^ 2 ≤ x) (h2 : x < (k + 1) ^ 2)
    (h3 : K ^ 2 ≤ x) (h4 : x < (K + 1) ^ 2) : k = K := by
  rcases lt_trichotomy k K with h | h | h
  · have := Nat.pow_le_pow_left (show k + 1 ≤ K by omega) 2
    omega
  · exact h
  · have := Nat.pow_le_pow_left (show K + 1 ≤ k by omega) 2
    omega

/-- $P'_0$ (`sqBlocksRow 0`) and $P'_1$ (`sqBlocksRow 1`) form a disjoint partition of
$\mathbb{N}_{>0}$ (`posNatSet`). -/
theorem sqBlocksRow_partition :
    Disjoint (sqBlocksRow 0) (sqBlocksRow 1) ∧ sqBlocksRow 0 ∪ sqBlocksRow 1 = posNatSet := by
  refine ⟨Set.disjoint_left.mpr ?_, Set.Subset.antisymm ?_ ?_⟩
  · rintro n ⟨k, -, hk, h1, h2⟩ ⟨k', -, hk', h1', h2'⟩
    have := sq_block_unique h1 h2 h1' h2'
    omega
  · rintro n (⟨k, hk, -, h1, -⟩ | ⟨k, hk, -, h1, -⟩)
    · exact (Nat.one_le_pow 2 k hk).trans h1
    · exact (Nat.one_le_pow 2 k hk).trans h1
  · intro n hn
    rw [mem_posNatSet_iff] at hn
    have h1 := Nat.sqrt_le' n
    have h2 := Nat.lt_succ_sqrt' n
    have h3 : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr hn
    rcases Nat.mod_two_eq_zero_or_one (Nat.sqrt n) with h | h
    · exact Or.inl ⟨Nat.sqrt n, h3, h, h1, h2⟩
    · exact Or.inr ⟨Nat.sqrt n, h3, h, h1, h2⟩

/-- `exampleBlocksSet` is contained in $\mathbb{N}_{>0} \times \mathbb{N}_{>0}$. -/
theorem exampleBlocksSet_subset_posNatSet :
    exampleBlocksSet ⊆ posNatSet ×ˢ posNatSet := by
  have hcol : ∀ c m, m ∈ sqBlocksCol c → m ∈ posNatSet := fun c m hm ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact absurd hm (zero_not_mem_sqBlocksCol c)
    · exact hpos
  rintro ⟨n, m⟩ (⟨hn, hm⟩ | ⟨hn, hm⟩)
  · exact ⟨sqBlocksRow_partition.2.le (Or.inl hn), hcol 0 m hm⟩
  · exact ⟨sqBlocksRow_partition.2.le (Or.inr hn), hcol 1 m hm⟩

private lemma shiftInter_sqBlocks_lt {c : ℕ} (hc : c ≤ 1) {s : ℤ} {m : ℕ}
    (hm : m ∈ shiftInterNat (sqBlocksCol c) (sqBlocksRow c) s) :
    (m : ℤ) < (2 * |s| + 1) ^ 2 := by
  obtain ⟨⟨k, hk1, hkc, r, rfl, hr1, hr2⟩, g, ⟨k', -, hk'c, hg1, hg2⟩, hmg⟩ := hm
  rw [mem_posNatSet_iff] at hk1
  have hsq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
  by_cases hks : (k : ℤ) ≤ 2 * |s|
  · have h1 : ((k + 1 : ℕ) : ℤ) ^ 2 ≤ (2 * |s| + 1) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      linarith
    have h2 : k ^ 2 + r < (k + 1) ^ 2 := by omega
    have h3 : ((k ^ 2 + r : ℕ) : ℤ) < ((k + 1 : ℕ) : ℤ) ^ 2 := by exact_mod_cast h2
    linarith
  · exfalso
    have hgk : k ^ 2 ≤ g ∧ g < (k + 1) ^ 2 := by
      generalize k ^ 2 = K2 at *
      generalize (k + 1) ^ 2 = K3 at *
      rcases abs_cases s with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hks <;> omega
    have heq := sq_block_unique hgk.1 hgk.2 hg1 hg2
    omega

private lemma card_sqBlocksCol_block (c K : ℕ) [DecidablePred (· ∈ sqBlocksCol c)] :
    ((Finset.Ico (K ^ 2) ((K + 1) ^ 2)).filter (· ∈ sqBlocksCol c)).card =
      if K % 2 = 1 - c then K else 0 := by
  have hsq : (K + 1) ^ 2 = K ^ 2 + 2 * K + 1 := by ring
  split_ifs with hK
  · by_cases hK0 : K = 0
    · subst hK0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m hm hmem
      simp only [Finset.mem_Ico] at hm
      have hm0 : m = 0 := by omega
      exact zero_not_mem_sqBlocksCol c (hm0 ▸ hmem)
    · have hset : (Finset.Ico (K ^ 2) ((K + 1) ^ 2)).filter (· ∈ sqBlocksCol c) =
          Finset.Ico (K ^ 2 + (K + 1) / 2) (K ^ 2 + (3 * K + 1) / 2) := by
        ext m
        rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨h1, h2⟩, k, _, _, r, rfl, hr1, hr2⟩
          have hk : k = K := sq_block_unique (Nat.le_add_right _ _)
            (by have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
                omega) h1 h2
          subst hk
          omega
        · rintro ⟨h1, h2⟩
          exact ⟨⟨by omega, by omega⟩, K, mem_posNatSet_iff.mpr (by omega), hK, m - K ^ 2,
            by omega, by omega, by omega⟩
      rw [hset, Nat.card_Ico]
      omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro m hm ⟨k, -, hkp, r, rfl, -, hr2⟩
    simp only [Finset.mem_Ico] at hm
    have hk : k = K := sq_block_unique (Nat.le_add_right _ _)
      (by have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
          omega) hm.1 hm.2
    exact hK (hk ▸ hkp)

private lemma card_range_filter_split (S : Set ℕ) [DecidablePred (· ∈ S)] {a b : ℕ} (hab : a ≤ b) :
    ((Finset.range b).filter (· ∈ S)).card =
      ((Finset.range a).filter (· ∈ S)).card + ((Finset.Ico a b).filter (· ∈ S)).card := by
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico, ← Finset.card_union_of_disjoint,
    ← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) hab]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

private lemma card_sqBlocksCol_sq {c : ℕ} (hc : c ≤ 1) [DecidablePred (· ∈ sqBlocksCol c)]
    (K : ℕ) :
    4 * ((Finset.range (K ^ 2)).filter (· ∈ sqBlocksCol c)).card ≤ K ^ 2 ∧
      K ^ 2 ≤ 4 * ((Finset.range (K ^ 2)).filter (· ∈ sqBlocksCol c)).card + 2 * K + 2 := by
  have step : ∀ M : ℕ, ((Finset.range ((M + 1) ^ 2)).filter (· ∈ sqBlocksCol c)).card =
      ((Finset.range (M ^ 2)).filter (· ∈ sqBlocksCol c)).card +
        if M % 2 = 1 - c then M else 0 := fun M ↦ by
    rw [card_range_filter_split _ (Nat.pow_le_pow_left (Nat.le_succ M) 2), card_sqBlocksCol_block]
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    match K, ih with
    | 0, _ => simp
    | 1, _ =>
      rw [one_pow, Finset.range_one, Finset.filter_singleton]
      split_ifs with h0
      · exact absurd h0 (zero_not_mem_sqBlocksCol c)
      · simp
    | K + 2, ih =>
      have h := ih K (by omega)
      have e1 := step K
      have e2 := step (K + 1)
      have hsq2 : (K + 1 + 1) ^ 2 = K ^ 2 + 4 * K + 4 := by ring
      rw [e1] at e2
      rw [show K + 2 = K + 1 + 1 from rfl, e2, hsq2]
      by_cases hp : K % 2 = 1 - c
      · have hp' : (K + 1) % 2 ≠ 1 - c := by omega
        simp only [hp, ↓reduceIte, hp']
        omega
      · have hp' : (K + 1) % 2 = 1 - c := by omega
        simp only [hp, ↓reduceIte, hp']
        omega

private lemma tendsto_natSqrt_atTop : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b ^ 2, fun _ ha ↦ (Nat.sqrt_eq' b) ▸ Nat.sqrt_le_sqrt ha⟩

/-- Both $S'_0$ (`sqBlocksCol 0`) and $S'_1$ (`sqBlocksCol 1`) have natural density $1 / 4$ along
$\Phi_N = [1, N]$. -/
theorem hasFolnerDensity_sqBlocksCol {c : ℕ} (hc : c ≤ 1) :
    HasFolnerDensity (fun N ↦ Finset.Icc 1 N) (sqBlocksCol c) (1 / 4) := by
  classical
  rw [hasFolnerDensity_iff]
  have hcard_eq : ∀ N : ℕ,
      ((Finset.Icc 1 N).filter (· ∈ sqBlocksCol c)).card =
        ((Finset.range (N + 1)).filter (· ∈ sqBlocksCol c)).card := fun N ↦ by
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    refine ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨by omega, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨?_, by omega⟩, h3⟩⟩
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact absurd h3 (zero_not_mem_sqBlocksCol c)
    · exact hpos
  have key : ∀ N : ℕ, 1 ≤ N →
      1 / 4 - 2 / (Nat.sqrt N : ℝ) ≤
          AddCommGroup.folnerRelDensity (Finset.Icc 1 N) (sqBlocksCol c) ∧
        AddCommGroup.folnerRelDensity (Finset.Icc 1 N) (sqBlocksCol c) ≤
          1 / 4 + 2 / (Nat.sqrt N : ℝ) := by
    intro N hN
    have hK1 : 1 ≤ Nat.sqrt N := Nat.sqrt_pos.mpr hN
    have hK2 : Nat.sqrt N ^ 2 ≤ N := Nat.sqrt_le' N
    have hK3 : N < (Nat.sqrt N + 1) ^ 2 := Nat.lt_succ_sqrt' N
    generalize Nat.sqrt N = K at *
    have hsq : (K + 1) ^ 2 = K ^ 2 + 2 * K + 1 := by ring
    have s1 := card_range_filter_split (sqBlocksCol c) (show K ^ 2 ≤ N + 1 by omega)
    have s2 := card_range_filter_split (sqBlocksCol c) (show N + 1 ≤ (K + 1) ^ 2 by omega)
    have s3 := card_range_filter_split (sqBlocksCol c)
      (Nat.pow_le_pow_left (show K ≤ K + 1 by omega) 2)
    rw [card_sqBlocksCol_block] at s3
    have hb := card_sqBlocksCol_sq hc K
    have hite : (if K % 2 = 1 - c then K else 0) ≤ K := by split_ifs <;> omega
    rw [AddCommGroup.folnerRelDensity_eq_card_filter_div, hcard_eq, Nat.card_Icc,
      Nat.add_sub_cancel]
    set cnt := ((Finset.range (N + 1)).filter (· ∈ sqBlocksCol c)).card
    have e1 : 4 * cnt ≤ N + 4 * K := by omega
    have e2 : N ≤ 4 * cnt + 4 * K + 2 := by omega
    have r1 : (4 : ℝ) * (cnt : ℝ) ≤ (N : ℝ) + 4 * (K : ℝ) := by exact_mod_cast e1
    have r2 : (N : ℝ) ≤ (4 : ℝ) * (cnt : ℝ) + 4 * (K : ℝ) + 2 := by exact_mod_cast e2
    have rK : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have rN : (K : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hK2
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
    have h2 : 2 * (K : ℝ) ≤ 2 / (K : ℝ) * (N : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hKpos]
      nlinarith
    exact ⟨by rw [le_div_iff₀ hNpos, sub_mul]; linarith,
      by rw [div_le_iff₀ hNpos, add_mul]; linarith⟩
  have hs : Tendsto (fun N : ℕ ↦ 2 / (Nat.sqrt N : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_natSqrt_atTop)
  have hlo : Tendsto (fun N : ℕ ↦ 1 / 4 - 2 / (Nat.sqrt N : ℝ)) atTop (𝓝 (1 / 4)) := by
    simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub hs
  have hhi : Tendsto (fun N : ℕ ↦ 1 / 4 + 2 / (Nat.sqrt N : ℝ)) atTop (𝓝 (1 / 4)) := by
    simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ))).add hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN using (key N hN).1
  · filter_upwards [eventually_ge_atTop 1] with N hN using (key N hN).2

/-- Properties of the square-block construction `exampleBlocksSet`:
* every element of $S'_c \cap (P'_c + s)$ ($c \in \{0, 1\}$) is strictly smaller than
  $(2 |s| + 1)^2$;
* $\Phi_N = [1, N]$ is a Følner sequence in $\mathbb{N}_{>0}$, both $S'_0$ and $S'_1$ have natural
  density $1/4$, and every row fibre $A'_n$ ($n \ge 1$) has natural density $1/4$ (including upper
  natural density `Dynamics.upperNaturalDensity (rowFibre exampleBlocksSet n) = 1 / 4`);
* consequently $\liminf_{n \to \infty} d_\Phi(A'_n) = 1/4 > 0$. -/
theorem prop_examples_blocks :
    (∀ (s : ℤ) (m : ℕ), m ∈ shiftInterNat (sqBlocksCol 0) (sqBlocksRow 0) s →
      (m : ℤ) < (2 * |s| + 1) ^ 2) ∧
      (∀ (s : ℤ) (m : ℕ), m ∈ shiftInterNat (sqBlocksCol 1) (sqBlocksRow 1) s →
        (m : ℤ) < (2 * |s| + 1) ^ 2) ∧
      IsPosNatFolnerSeq (fun N ↦ Finset.Icc 1 N) ∧
      HasFolnerDensity (fun N ↦ Finset.Icc 1 N) (sqBlocksCol 0) (1 / 4) ∧
      HasFolnerDensity (fun N ↦ Finset.Icc 1 N) (sqBlocksCol 1) (1 / 4) ∧
      (∀ n ∈ posNatSet,
        HasFolnerDensity (fun N ↦ Finset.Icc 1 N) (rowFibre exampleBlocksSet n) (1 / 4) ∧
          Dynamics.upperNaturalDensity (rowFibre exampleBlocksSet n) = 1 / 4) ∧
      Filter.liminf
        (fun n : ℕ ↦ folnerLowerDensity (fun N ↦ Finset.Icc 1 N) (rowFibre exampleBlocksSet n))
        Filter.atTop = 1 / 4 := by
  have hd0 := hasFolnerDensity_sqBlocksCol (c := 0) (by norm_num)
  have hd1 := hasFolnerDensity_sqBlocksCol (c := 1) (by norm_num)
  have hpart := sqBlocksRow_partition
  have hfib_dens : ∀ n ∈ posNatSet,
      HasFolnerDensity (fun N ↦ Finset.Icc 1 N) (rowFibre exampleBlocksSet n) (1 / 4) := by
    intro n hn
    rw [← hpart.2] at hn
    rcases hn with hn0 | hn1
    · rw [exampleBlocksSet_def, fibre_eq_left hpart.1 hn0]
      exact hd0
    · rw [exampleBlocksSet_def, fibre_eq_right hpart.1 hn1]
      exact hd1
  have hfib_nat : ∀ n ∈ posNatSet,
      Dynamics.upperNaturalDensity (rowFibre exampleBlocksSet n) = 1 / 4 := by
    intro n hn
    rw [Dynamics.upperNaturalDensity_def]
    have htend : Tendsto (fun N : ℕ ↦
        (Dynamics.prefixCardIcc (rowFibre exampleBlocksSet n) N : ℝ) / (N : ℝ))
        atTop (𝓝 (1 / 4)) := by
      refine (hfib_dens n hn).congr fun N ↦ ?_
      rw [AddCommGroup.folnerRelDensity_def, Dynamics.prefixCardIcc_def, Finset.coe_Icc,
        Nat.card_Icc, Nat.add_sub_cancel]
    exact htend.limsup_eq
  refine ⟨fun _ _ hm ↦ shiftInter_sqBlocks_lt (by norm_num) hm,
    fun _ _ hm ↦ shiftInter_sqBlocks_lt (by norm_num) hm,
    isPosNatFolnerSeq_Icc tendsto_id,
    hd0, hd1, fun n hn ↦ ⟨hfib_dens n hn, hfib_nat n hn⟩, ?_⟩
  have hev : ∀ᶠ n : ℕ in atTop,
      folnerLowerDensity (fun N ↦ Finset.Icc 1 N) (rowFibre exampleBlocksSet n) = 1 / 4 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hfib_dens n hn).upper_and_lower_eq.2
  exact Filter.liminf_congr hev |>.trans (liminf_const (1 / 4 : ℝ))

/-! ### Main Theorem: Negative Answer to Question 5.10 -/

/-- Scale-$4^k$ counterexample to Question 5.10: every row fibre of `example4kSet` over
$\mathbb{N}_{>0}$ has density $1/2$ or $1/6$ along $\Phi_N = [1, 4^N]$, yet no infinite
$B \subseteq \mathbb{N}$ and shift $t \in \mathbb{Z}^2$ place all ordered pairs
$(b_1 + t_1, b_2 + t_2)$ ($b_1 < b_2$) inside `example4kSet`. -/
theorem thm_q510_4k :
    IsPosNatFolnerSeq (fun N ↦ Finset.Icc 1 (4 ^ N)) ∧
      (∀ n ∈ posNatSet,
        HasFolnerDensity (fun N ↦ Finset.Icc 1 (4 ^ N)) (rowFibre example4kSet n) (1 / 2) ∨
          HasFolnerDensity (fun N ↦ Finset.Icc 1 (4 ^ N)) (rowFibre example4kSet n) (1 / 6)) ∧
      0 < Filter.liminf
        (fun n : ℕ ↦ folnerLowerDensity (fun N ↦ Finset.Icc 1 (4 ^ N)) (rowFibre example4kSet n))
        Filter.atTop ∧
      ¬ ∃ (B : Set ℕ) (t : ℤ × ℤ),
        B.Infinite ∧ ContainsOrderedPairTranslate example4kSet B t := by
  obtain ⟨hb0, hb1, hfol, -, -, hfib, hliminf⟩ := prop_examples_4k
  refine ⟨hfol, fun n hn ↦ ?_, hliminf, ?_⟩
  · rcases hfib n hn with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rw [example4kSet_def]
    exact (lem_criterion scale4kRow_partition.1
      (fun s ↦ finite_of_natCast_lt _ (hb0 s))
      (fun s ↦ finite_of_natCast_lt _ (hb1 s))).2.2

/-- Square-block counterexample to Question 5.10: every row fibre of `exampleBlocksSet` over
$\mathbb{N}_{>0}$ has natural density $1/4$ along $\Phi_N = [1, N]$, yet no infinite
$B \subseteq \mathbb{N}$ and shift $t \in \mathbb{Z}^2$ place all ordered pairs
$(b_1 + t_1, b_2 + t_2)$ ($b_1 < b_2$) inside `exampleBlocksSet`. -/
theorem thm_q510_blocks :
    exampleBlocksSet ⊆ posNatSet ×ˢ posNatSet ∧
      IsPosNatFolnerSeq (fun N ↦ Finset.Icc 1 N) ∧
      (∀ n ∈ posNatSet,
        HasFolnerDensity (fun N ↦ Finset.Icc 1 N) (rowFibre exampleBlocksSet n) (1 / 4)) ∧
      Filter.liminf
        (fun n : ℕ ↦ folnerLowerDensity (fun N ↦ Finset.Icc 1 N) (rowFibre exampleBlocksSet n))
        Filter.atTop = 1 / 4 ∧
      ¬ ∃ (B : Set ℕ) (t : ℤ × ℤ),
        B.Infinite ∧ ContainsOrderedPairTranslate exampleBlocksSet B t := by
  obtain ⟨hb0, hb1, hfol, -, -, hfib, hliminf⟩ := prop_examples_blocks
  refine ⟨exampleBlocksSet_subset_posNatSet, hfol, fun n hn ↦ (hfib n hn).1, hliminf, ?_⟩
  rw [exampleBlocksSet_def]
  exact (lem_criterion sqBlocksRow_partition.1
    (fun s ↦ finite_of_natCast_lt _ (hb0 s))
    (fun s ↦ finite_of_natCast_lt _ (hb1 s))).2.2

/-- **Negative Answer to Question 5.10**: there exist $A \subseteq \mathbb{N}_{>0}^2$ and a Følner
sequence $\Phi$ on $\mathbb{N}_{>0}$ such that every row fibre $A_n$ ($n \ge 1$) has density $1/4$
along $\Phi$ (with $\liminf_{n \to \infty} d_\Phi(A_n) = 1/4 > 0$), yet for no infinite subset
$B \subseteq \mathbb{N}$ and no $t \in \mathbb{Z}^2$ (in particular, no $t \in \mathbb{N}_{>0}^2$)
do all pairs $(b_1 + t_1, b_2 + t_2)$ with $b_1 < b_2$ in $B$ belong to $A$. -/
theorem thm_q510_negative :
    ∃ (A : Set (ℕ × ℕ)) (Φ : ℕ → Finset ℕ),
      A ⊆ posNatSet ×ˢ posNatSet ∧
      IsPosNatFolnerSeq Φ ∧
      (∀ n ∈ posNatSet, HasFolnerDensity Φ (rowFibre A n) (1 / 4)) ∧
      0 < Filter.liminf (fun n : ℕ ↦ folnerLowerDensity Φ (rowFibre A n)) Filter.atTop ∧
      ¬ ∃ (B : Set ℕ) (t : ℤ × ℤ), B.Infinite ∧ ContainsOrderedPairTranslate A B t := by
  obtain ⟨hsub, hfol, hfib, hliminf, havoid⟩ := thm_q510_blocks
  exact ⟨exampleBlocksSet, fun N ↦ Finset.Icc 1 N, hsub, hfol, hfib, by linarith, havoid⟩

end Papers.arxiv_2610_39637
