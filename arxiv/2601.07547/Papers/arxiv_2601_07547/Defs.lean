module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentu Song, Kui Cai, Tony Q. S. Quek, "On
   the Sequence Reconstruction Problem for the Single-Deletion Two-Substitution Channel",
   arXiv:2601.07547 (v2), https://arxiv.org/abs/2601.07547. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SpherePacking
public import PaperLib.InformationTheory.Coding.VarshamovTenengolts

import Mathlib.Data.Fintype.Pi

/-!
# Channel Definitions, Error Balls, Read Coverage, and Substitution Volumes

This module formalizes the core definitions of Section II (Preliminaries) and the volume formulas
of Section II.A (Intersection of error balls for the substitution channel) of Wentu Song, Kui Cai,
and Tony Q. S. Quek, *On the Sequence Reconstruction Problem for the Single-Deletion
Two-Substitution Channel*, `arXiv:2601.07547v2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_07547.wordSupp`, `Papers.arxiv_2601_07547.diffSupp`:
  support $\mathrm{supp}(\bm x)$ of a $q$-ary word and difference support
  $\mathrm{supp}(\bm x - \bm x') = \{i : x_i \neq x'_i\}$.
* `Papers.arxiv_2601_07547.subBallFinset`, `Papers.arxiv_2601_07547.delSubBallFinset`,
  `Papers.arxiv_2601_07547.delBallFinset`: finite-set representations of the $s$-substitution
  ball $B^{\mathrm{S}}_s(\bm x)$, the $t$-deletion $s$-substitution ball
  $B^{\mathrm{DS}}_{t,s}(\bm x)$, and the $t$-deletion ball $B^{\mathrm{D}}_t(\bm x)$.
* `Papers.arxiv_2601_07547.ballInter`, `Papers.arxiv_2601_07547.subBallInter`,
  `Papers.arxiv_2601_07547.delBallInter`, `Papers.arxiv_2601_07547.delSubBallInter`:
  pairwise error-ball intersections $B(\bm x, \bm x') = B(\bm x) \cap B(\bm x')$.
* `Papers.arxiv_2601_07547.readCoverage`, `Papers.arxiv_2601_07547.IsReconstructionCode`:
  read coverage $\nu(\mathscr C; B)$ and $(n, N, B)$-reconstruction codes.
* `Papers.arxiv_2601_07547.xi0`, `Papers.arxiv_2601_07547.eta`,
  `Papers.arxiv_2601_07547.xiTwo`, `Papers.arxiv_2601_07547.xi`:
  combinatorial substitution-ball volume $\xi^{q,n}_{0,s}$ and pairwise substitution-ball
  intersection volume $\xi^{q,n}_{d,s}$.

## Source correspondence

* Section II Preliminaries (lines 217–263): `wordSupp`, `diffSupp`, `subBallFinset`,
  `delSubBallFinset`, `delBallFinset`, `ballInter`, `subBallInter`, `delBallInter`,
  `delSubBallInter`, `readCoverage`, `IsReconstructionCode`.
* Section II.A, Eq. (1) (`\label{eq-lmd-0s}`, line 309): `xi0`, `card_subBallFinset`,
  `card_subBallInter_self`.
* Section II.A, Eqs. (2)–(3) (`\label{eq-lmd-ds2}`, lines 314–332):
  `eta`, `xiTwo`, `xi`, `xi_two_eq_xiTwo`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07547

open Finset

/-! ### Section II: Supports, Error Balls, Read Coverage, and Reconstruction Codes -/

/-- Support $\mathrm{supp}(\bm x) = \{i \in [n] : x_i \neq 0\}$ of a $q$-ary word
$\bm x \in \Sigma_q^n$. -/
def wordSupp {n q : ℕ} [NeZero q] (x : Fin n → Fin q) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ x i ≠ 0)

theorem wordSupp_def {n q : ℕ} [NeZero q] (x : Fin n → Fin q) :
    wordSupp x = Finset.univ.filter (fun i ↦ x i ≠ 0) := by
  rfl

@[simp, grind =]
theorem mem_wordSupp {n q : ℕ} [NeZero q] {x : Fin n → Fin q} {i : Fin n} :
    i ∈ wordSupp x ↔ x i ≠ 0 := by
  simp [wordSupp]

/-- Difference support $\mathrm{supp}(\bm x - \bm x') = \{i \in [n] : x_i \neq x'_i\}$ of two
$q$-ary words $\bm x, \bm x' \in \Sigma_q^n$. -/
def diffSupp {n q : ℕ} (x x' : Fin n → Fin q) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ x i ≠ x' i)

theorem diffSupp_def {n q : ℕ} (x x' : Fin n → Fin q) :
    diffSupp x x' = Finset.univ.filter (fun i ↦ x i ≠ x' i) := by
  rfl

@[simp, grind =]
theorem mem_diffSupp {n q : ℕ} {x x' : Fin n → Fin q} {i : Fin n} :
    i ∈ diffSupp x x' ↔ x i ≠ x' i := by
  simp [diffSupp]

theorem notMem_diffSupp {n q : ℕ} {x x' : Fin n → Fin q} {i : Fin n} :
    i ∉ diffSupp x x' ↔ x i = x' i := by
  simp [diffSupp]

@[simp]
theorem card_diffSupp_eq_hammingDist {n q : ℕ} (x x' : Fin n → Fin q) :
    (diffSupp x x').card = hammingDist x x' := by
  rfl

@[simp]
theorem diffSupp_self {n q : ℕ} (x : Fin n → Fin q) :
    diffSupp x x = ∅ := by
  ext i
  simp

theorem diffSupp_comm {n q : ℕ} (x x' : Fin n → Fin q) :
    diffSupp x x' = diffSupp x' x := by
  ext i
  simp [ne_comm]

theorem diffSupp_eq_empty_iff {n q : ℕ} {x x' : Fin n → Fin q} :
    diffSupp x x' = ∅ ↔ x = x' := by
  rw [← Finset.card_eq_zero, card_diffSupp_eq_hammingDist, hammingDist_eq_zero]

/-- The $s$-substitution ball $B^{\mathrm{S}}_s(\bm x)$ of $\bm x \in \Sigma_q^n$ as a `Finset`. -/
noncomputable def subBallFinset {n q : ℕ} (s : ℕ) (x : Fin n → Fin q) :
    Finset (Fin n → Fin q) :=
  TauCeti.hammingBall x s

theorem subBallFinset_def {n q : ℕ} (s : ℕ) (x : Fin n → Fin q) :
    subBallFinset s x = TauCeti.hammingBall x s := by
  rfl

@[simp, grind =]
theorem mem_subBallFinset {n q : ℕ} {s : ℕ} {x y : Fin n → Fin q} :
    y ∈ subBallFinset s x ↔ hammingDist x y ≤ s :=
  TauCeti.mem_hammingBall

theorem mem_subBallFinset_iff_card_diffSupp {n q : ℕ} {s : ℕ} {x y : Fin n → Fin q} :
    y ∈ subBallFinset s x ↔ (diffSupp y x).card ≤ s := by
  rw [mem_subBallFinset, card_diffSupp_eq_hammingDist, hammingDist_comm]

theorem self_mem_subBallFinset {n q : ℕ} (s : ℕ) (x : Fin n → Fin q) :
    x ∈ subBallFinset s x :=
  TauCeti.self_mem_hammingBall x s

@[simp]
theorem subBallFinset_zero {n q : ℕ} (x : Fin n → Fin q) :
    subBallFinset 0 x = {x} :=
  TauCeti.hammingBall_zero x

/-- The $t$-deletion $s$-substitution ball $B^{\mathrm{DS}}_{t,s}(\bm x)$ of
$\bm x \in \Sigma_q^n$ as a `Finset`. -/
noncomputable def delSubBallFinset {n q : ℕ} (t s : ℕ) (x : Fin n → Fin q) :
    Finset (Fin (n - t) → Fin q) := by
  classical exact Finset.univ.filter (fun y ↦ y ∈ TauCeti.delSubBall x t s)

theorem delSubBallFinset_def {n q : ℕ} (t s : ℕ) (x : Fin n → Fin q) :
    delSubBallFinset t s x =
      by classical exact Finset.univ.filter (fun y ↦ y ∈ TauCeti.delSubBall x t s) := by
  rfl

@[simp, grind =]
theorem mem_delSubBallFinset {n q : ℕ} {t s : ℕ} {x : Fin n → Fin q}
    {y : Fin (n - t) → Fin q} :
    y ∈ delSubBallFinset t s x ↔ y ∈ TauCeti.delSubBall x t s := by
  classical simp [delSubBallFinset]

@[simp]
theorem coe_delSubBallFinset {n q : ℕ} (t s : ℕ) (x : Fin n → Fin q) :
    (delSubBallFinset t s x : Set (Fin (n - t) → Fin q)) = TauCeti.delSubBall x t s := by
  ext y
  simp

/-- The $t$-deletion ball $B^{\mathrm{D}}_t(\bm x) \triangleq B^{\mathrm{DS}}_{t,0}(\bm x)$ of
$\bm x \in \Sigma_q^n$ as a `Finset`. -/
noncomputable def delBallFinset {n q : ℕ} (t : ℕ) (x : Fin n → Fin q) :
    Finset (Fin (n - t) → Fin q) :=
  delSubBallFinset t 0 x

theorem delBallFinset_def {n q : ℕ} (t : ℕ) (x : Fin n → Fin q) :
    delBallFinset t x = delSubBallFinset t 0 x := by
  rfl

@[simp, grind =]
theorem mem_delBallFinset {n q : ℕ} {t : ℕ} {x : Fin n → Fin q}
    {y : Fin (n - t) → Fin q} :
    y ∈ delBallFinset t x ↔ y ∈ TauCeti.delSubBall x t 0 := by
  simp [delBallFinset]

private lemma orderEmb_fin_self_eq_id {n : ℕ} (ι : Fin n ↪o Fin n) (i : Fin n) :
    ι i = i := by
  have hcard : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  have hmem : ∀ j : Fin n, ι j ∈ (Finset.univ : Finset (Fin n)) := fun _ ↦ Finset.mem_univ _
  have heq1 := Finset.orderEmbOfFin_unique hcard hmem ι.strictMono
  have heq2 := Finset.orderEmbOfFin_unique hcard (fun j : Fin n ↦ Finset.mem_univ j)
    (OrderIso.refl (Fin n)).strictMono
  exact congrFun (heq1.trans heq2.symm) i

/-- With $0$ deletions, the deletion–substitution ball $B^{\mathrm{DS}}_{0,s}(\bm x)$ coincides
with the substitution ball $B^{\mathrm{S}}_s(\bm x)$. -/
@[simp]
theorem delSubBallFinset_zero_left {n q : ℕ} (s : ℕ) (x : Fin n → Fin q) :
    delSubBallFinset 0 s x = subBallFinset s x := by
  ext y
  rw [mem_delSubBallFinset, TauCeti.mem_delSubBall_def, mem_subBallFinset]
  constructor
  · rintro ⟨_, ι, hdist⟩
    have hcomp : x ∘ ι = x := funext fun i ↦ congrArg x (orderEmb_fin_self_eq_id ι i)
    rwa [hcomp] at hdist
  · intro hdist
    exact ⟨Nat.zero_le n, (OrderIso.refl (Fin n)).toOrderEmbedding, hdist⟩

@[simp]
theorem delBallFinset_zero {n q : ℕ} (x : Fin n → Fin q) :
    delBallFinset 0 x = {x} := by
  rw [delBallFinset_def, delSubBallFinset_zero_left, subBallFinset_zero]

private lemma orderEmb_sub_one_eq_deleteIdx {n : ℕ} (hn : 1 ≤ n)
    (ι : Fin (n - 1) ↪o Fin n) :
    ∃ j : Fin n, ∀ i : Fin (n - 1), ι i = Fin.deleteIdx j i := by
  classical
  let s : Finset (Fin n) := Finset.univ.map ι.toEmbedding
  have hscard : s.card = n - 1 := by simp [s]
  have hcompl : (Finset.univ \ s).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hscard]
    omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcompl
  refine ⟨j, fun i ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hmem : ∀ k : Fin m, ι k ∈ ({j}ᶜ : Finset (Fin (m + 1))) := by
    intro k
    rw [Finset.mem_compl, Finset.mem_singleton]
    intro h
    have h1 : j ∈ s := h ▸ Finset.mem_map_of_mem ι.toEmbedding (Finset.mem_univ k)
    have h2 : j ∈ Finset.univ \ s := hj ▸ Finset.mem_singleton_self j
    exact (Finset.mem_sdiff.mp h2).2 h1
  have hcard_c : ({j}ᶜ : Finset (Fin (m + 1))).card = m := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton, Nat.add_sub_cancel]
  have heq := Finset.orderEmbOfFin_unique hcard_c hmem ι.strictMono
  have hi := congrFun heq i
  rw [Finset.orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb,
    Fin.succAboveOrderEmb_apply] at hi
  exact hi.trans (Fin.deleteIdx_succ j i).symm

/-- For $t = 1$, a word $\bm y \in \Sigma_q^{n-1}$ belongs to $B^{\mathrm{DS}}_{1,s}(\bm x)$ if and
only if $\bm y \in B^{\mathrm{S}}_s(\bm x_{[n]\setminus\{j\}})$ for some deletion index
$j \in [n]$. -/
theorem mem_delSubBallFinset_one_iff {n q : ℕ} (s : ℕ) (x : Fin n → Fin q)
    (y : Fin (n - 1) → Fin q) :
    y ∈ delSubBallFinset 1 s x ↔
      ∃ j : Fin n, y ∈ subBallFinset s (TauCeti.deleteAt x j) := by
  rw [mem_delSubBallFinset, TauCeti.mem_delSubBall_def]
  constructor
  · rintro ⟨hn, ι, hdist⟩
    obtain ⟨j, hj⟩ := orderEmb_sub_one_eq_deleteIdx hn ι
    refine ⟨j, ?_⟩
    rw [mem_subBallFinset]
    have hcomp : x ∘ ι = TauCeti.deleteAt x j := funext fun i ↦ congrArg x (hj i)
    rwa [← hcomp]
  · rintro ⟨j, hj⟩
    rw [mem_subBallFinset] at hj
    have hn : 1 ≤ n := j.pos
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero j.pos.ne'
    refine ⟨hn, j.succAboveOrderEmb, ?_⟩
    exact hj

/-- Decomposition of the single-deletion $s$-substitution ball into the union of $s$-substitution
balls around all single-deletion descendants:
$B^{\mathrm{DS}}_{1,s}(\bm x) = \bigcup_{j \in [n]} B^{\mathrm{S}}_s(\bm x_{[n]\setminus\{j\}})$. -/
theorem delSubBallFinset_one_eq_biUnion {n q : ℕ} (s : ℕ) (x : Fin n → Fin q) :
    delSubBallFinset 1 s x =
      Finset.univ.biUnion (fun j : Fin n ↦ subBallFinset s (TauCeti.deleteAt x j)) := by
  ext y
  rw [mem_delSubBallFinset_one_iff, Finset.mem_biUnion]
  simp

/-- Pairwise error-ball intersection $B(\bm x, \bm x') = B(\bm x) \cap B(\bm x')$ for a general
channel ball operator $B$. -/
def ballInter {α β : Type*} [DecidableEq β] (B : α → Finset β) (x x' : α) : Finset β :=
  B x ∩ B x'

theorem ballInter_def {α β : Type*} [DecidableEq β] (B : α → Finset β) (x x' : α) :
    ballInter B x x' = B x ∩ B x' := by
  rfl

@[simp, grind =]
theorem mem_ballInter {α β : Type*} [DecidableEq β] {B : α → Finset β} {x x' : α} {y : β} :
    y ∈ ballInter B x x' ↔ y ∈ B x ∧ y ∈ B x' :=
  Finset.mem_inter

@[simp]
theorem ballInter_self {α β : Type*} [DecidableEq β] (B : α → Finset β) (x : α) :
    ballInter B x x = B x :=
  Finset.inter_self (B x)

theorem ballInter_comm {α β : Type*} [DecidableEq β] (B : α → Finset β) (x x' : α) :
    ballInter B x x' = ballInter B x' x :=
  Finset.inter_comm (B x) (B x')

/-- Pairwise intersection $B^{\mathrm{S}}_s(\bm x, \bm x') =
B^{\mathrm{S}}_s(\bm x) \cap B^{\mathrm{S}}_s(\bm x')$ of $s$-substitution balls. -/
noncomputable def subBallInter {n q : ℕ} (s : ℕ) (x x' : Fin n → Fin q) :
    Finset (Fin n → Fin q) :=
  subBallFinset s x ∩ subBallFinset s x'

theorem subBallInter_def {n q : ℕ} (s : ℕ) (x x' : Fin n → Fin q) :
    subBallInter s x x' = subBallFinset s x ∩ subBallFinset s x' := by
  rfl

@[simp, grind =]
theorem mem_subBallInter {n q : ℕ} {s : ℕ} {x x' y : Fin n → Fin q} :
    y ∈ subBallInter s x x' ↔ hammingDist x y ≤ s ∧ hammingDist x' y ≤ s := by
  rw [subBallInter_def, Finset.mem_inter, mem_subBallFinset, mem_subBallFinset]

@[simp]
theorem subBallInter_self {n q : ℕ} (s : ℕ) (x : Fin n → Fin q) :
    subBallInter s x x = subBallFinset s x :=
  Finset.inter_self _

theorem subBallInter_comm {n q : ℕ} (s : ℕ) (x x' : Fin n → Fin q) :
    subBallInter s x x' = subBallInter s x' x :=
  Finset.inter_comm _ _

theorem subBallInter_subset_left {n q : ℕ} (s : ℕ) (x x' : Fin n → Fin q) :
    subBallInter s x x' ⊆ subBallFinset s x :=
  Finset.inter_subset_left

theorem subBallInter_subset_right {n q : ℕ} (s : ℕ) (x x' : Fin n → Fin q) :
    subBallInter s x x' ⊆ subBallFinset s x' :=
  Finset.inter_subset_right

/-- Pairwise intersection $B^{\mathrm{D}}_t(\bm x, \bm x') =
B^{\mathrm{D}}_t(\bm x) \cap B^{\mathrm{D}}_t(\bm x')$ of $t$-deletion balls. -/
noncomputable def delBallInter {n q : ℕ} (t : ℕ) (x x' : Fin n → Fin q) :
    Finset (Fin (n - t) → Fin q) :=
  delBallFinset t x ∩ delBallFinset t x'

theorem delBallInter_def {n q : ℕ} (t : ℕ) (x x' : Fin n → Fin q) :
    delBallInter t x x' = delBallFinset t x ∩ delBallFinset t x' := by
  rfl

@[simp, grind =]
theorem mem_delBallInter {n q : ℕ} {t : ℕ} {x x' : Fin n → Fin q}
    {y : Fin (n - t) → Fin q} :
    y ∈ delBallInter t x x' ↔ y ∈ delBallFinset t x ∧ y ∈ delBallFinset t x' :=
  Finset.mem_inter

@[simp]
theorem delBallInter_self {n q : ℕ} (t : ℕ) (x : Fin n → Fin q) :
    delBallInter t x x = delBallFinset t x :=
  Finset.inter_self _

theorem delBallInter_comm {n q : ℕ} (t : ℕ) (x x' : Fin n → Fin q) :
    delBallInter t x x' = delBallInter t x' x :=
  Finset.inter_comm _ _

/-- Pairwise intersection $B^{\mathrm{DS}}_{t,s}(\bm x, \bm x') =
B^{\mathrm{DS}}_{t,s}(\bm x) \cap B^{\mathrm{DS}}_{t,s}(\bm x')$ of $t$-deletion
$s$-substitution balls. -/
noncomputable def delSubBallInter {n q : ℕ} (t s : ℕ) (x x' : Fin n → Fin q) :
    Finset (Fin (n - t) → Fin q) :=
  delSubBallFinset t s x ∩ delSubBallFinset t s x'

theorem delSubBallInter_def {n q : ℕ} (t s : ℕ) (x x' : Fin n → Fin q) :
    delSubBallInter t s x x' = delSubBallFinset t s x ∩ delSubBallFinset t s x' := by
  rfl

@[simp, grind =]
theorem mem_delSubBallInter {n q : ℕ} {t s : ℕ} {x x' : Fin n → Fin q}
    {y : Fin (n - t) → Fin q} :
    y ∈ delSubBallInter t s x x' ↔ y ∈ delSubBallFinset t s x ∧ y ∈ delSubBallFinset t s x' :=
  Finset.mem_inter

@[simp]
theorem delSubBallInter_self {n q : ℕ} (t s : ℕ) (x : Fin n → Fin q) :
    delSubBallInter t s x x = delSubBallFinset t s x :=
  Finset.inter_self _

theorem delSubBallInter_comm {n q : ℕ} (t s : ℕ) (x x' : Fin n → Fin q) :
    delSubBallInter t s x x' = delSubBallInter t s x' x :=
  Finset.inter_comm _ _

theorem ballInter_delSubBallFinset {n q : ℕ} (t s : ℕ) (x x' : Fin n → Fin q) :
    ballInter (delSubBallFinset t s) x x' = delSubBallInter t s x x' := by
  rfl

/-- The read coverage $\nu(\mathscr C; B) \triangleq \max\{|B(\bm x, \bm x')| :
\bm x, \bm x' \in \mathscr C, \bm x \neq \bm x'\}$ of a code $\mathscr C \subseteq \Sigma_q^n$
with respect to a channel ball operator $B$. -/
noncomputable def readCoverage {n q : ℕ} {β : Type*} [DecidableEq β]
    (C : Finset (Fin n → Fin q)) (B : (Fin n → Fin q) → Finset β) : ℕ :=
  ((C ×ˢ C).filter (fun p ↦ p.1 ≠ p.2)).sup (fun p ↦ (ballInter B p.1 p.2).card)

theorem readCoverage_def {n q : ℕ} {β : Type*} [DecidableEq β]
    (C : Finset (Fin n → Fin q)) (B : (Fin n → Fin q) → Finset β) :
    readCoverage C B =
      ((C ×ˢ C).filter (fun p ↦ p.1 ≠ p.2)).sup (fun p ↦ (ballInter B p.1 p.2).card) := by
  rfl

theorem card_ballInter_le_readCoverage {n q : ℕ} {β : Type*} [DecidableEq β]
    {C : Finset (Fin n → Fin q)} {B : (Fin n → Fin q) → Finset β}
    {x x' : Fin n → Fin q} (hx : x ∈ C) (hx' : x' ∈ C) (hne : x ≠ x') :
    (ballInter B x x').card ≤ readCoverage C B := by
  rw [readCoverage_def]
  have hmem : (x, x') ∈ (C ×ˢ C).filter (fun p ↦ p.1 ≠ p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx'⟩, hne⟩
  exact Finset.le_sup (f := fun p : (Fin n → Fin q) × (Fin n → Fin q) ↦
    (ballInter B p.1 p.2).card) hmem

theorem readCoverage_le_iff {n q : ℕ} {β : Type*} [DecidableEq β]
    {C : Finset (Fin n → Fin q)} {B : (Fin n → Fin q) → Finset β} {M : ℕ} :
    readCoverage C B ≤ M ↔
      ∀ x ∈ C, ∀ x' ∈ C, x ≠ x' → (ballInter B x x').card ≤ M := by
  rw [readCoverage_def, Finset.sup_le_iff]
  constructor
  · intro h x hx x' hx' hne
    exact h (x, x') (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx'⟩, hne⟩)
  · rintro h ⟨x, x'⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact h x hp.1.1 x' hp.1.2 hp.2

/-- A code $\mathscr C \subseteq \Sigma_q^n$ is an $(n, N, B)$-reconstruction code if its read
coverage satisfies $\nu(\mathscr C; B) < N$. -/
def IsReconstructionCode {n q : ℕ} {β : Type*} [DecidableEq β]
    (N : ℕ) (B : (Fin n → Fin q) → Finset β) (C : Finset (Fin n → Fin q)) : Prop :=
  readCoverage C B < N

theorem isReconstructionCode_def {n q : ℕ} {β : Type*} [DecidableEq β]
    (N : ℕ) (B : (Fin n → Fin q) → Finset β) (C : Finset (Fin n → Fin q)) :
    IsReconstructionCode N B C = (readCoverage C B < N) := by
  rfl

@[simp, grind =]
theorem isReconstructionCode_iff {n q : ℕ} {β : Type*} [DecidableEq β]
    {N : ℕ} {B : (Fin n → Fin q) → Finset β} {C : Finset (Fin n → Fin q)} :
    IsReconstructionCode N B C ↔ readCoverage C B < N :=
  Iff.rfl

theorem isReconstructionCode_iff_forall_lt {n q : ℕ} {β : Type*} [DecidableEq β]
    {N : ℕ} (hN : 0 < N) {B : (Fin n → Fin q) → Finset β} {C : Finset (Fin n → Fin q)} :
    IsReconstructionCode N B C ↔
      ∀ x ∈ C, ∀ x' ∈ C, x ≠ x' → (ballInter B x x').card < N := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [isReconstructionCode_iff, Nat.lt_succ_iff, readCoverage_le_iff]
  simp only [Nat.lt_succ_iff]

/-! ### Section II.A: Substitution Ball Volumes and Intersection Sizes -/

/-- The $s$-substitution ball volume
$\xi^{q,n}_{0,s} \triangleq \sum_{k=0}^s \binom{n}{k} (q - 1)^k$. -/
def xi0 (q n s : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (s + 1), n.choose k * (q - 1) ^ k

theorem xi0_def (q n s : ℕ) :
    xi0 q n s = ∑ k ∈ Finset.range (s + 1), n.choose k * (q - 1) ^ k := by
  rfl

theorem xi0_eq_hammingBallVolume (q n s : ℕ) :
    xi0 q n s = TauCeti.hammingBallVolume q n s := by
  rw [xi0_def, TauCeti.hammingBallVolume_def]

/-- Every $s$-substitution ball in $\Sigma_q^n$ has exact cardinality $\xi^{q,n}_{0,s}$. -/
@[simp]
theorem card_subBallFinset {n q : ℕ} (u : Fin n → Fin q) (s : ℕ) :
    (subBallFinset s u).card = xi0 q n s := by
  rw [subBallFinset_def, TauCeti.card_hammingBall, Fintype.card_fin, Fintype.card_fin,
    xi0_eq_hammingBallVolume]

/-- Self-intersection of an $s$-substitution ball in $\Sigma_q^n$ has cardinality
$\xi^{q,n}_{0,s}$. -/
theorem card_subBallInter_self {n q : ℕ} (u : Fin n → Fin q) (s : ℕ) :
    (subBallInter s u u).card = xi0 q n s := by
  rw [subBallInter_self, card_subBallFinset]

/-- Auxiliary summand
$\eta_{i,j} = (q - 2)^{d - i - j} \sum_{k=0}^{s - d + \min\{i,j\}} \binom{n - d}{k} (q - 1)^k$
for the pairwise substitution-ball intersection size $\xi^{q,n}_{d,s}$. -/
def eta (q n d s i j : ℕ) : ℕ :=
  (q - 2) ^ (d - i - j) *
    ∑ k ∈ Finset.range (s + min i j - d + 1), (n - d).choose k * (q - 1) ^ k

theorem eta_def (q n d s i j : ℕ) :
    eta q n d s i j =
      (q - 2) ^ (d - i - j) *
        ∑ k ∈ Finset.range (s + min i j - d + 1), (n - d).choose k * (q - 1) ^ k := by
  rfl

/-- Binary ($q = 2$) pairwise substitution-ball intersection volume $\xi^{2,n}_{d,s}$. -/
def xiTwo (n d s : ℕ) : ℕ :=
  if 1 ≤ d ∧ d ≤ s then
    ∑ i ∈ Finset.Icc 0 d, d.choose i *
      ∑ k ∈ Finset.range (s + min i (d - i) - d + 1), (n - d).choose k
  else if s < d ∧ d ≤ 2 * s then
    ∑ i ∈ Finset.Icc (d - s) s, d.choose i *
      ∑ k ∈ Finset.range (s + min i (d - i) - d + 1), (n - d).choose k
  else
    0

theorem xiTwo_def (n d s : ℕ) :
    xiTwo n d s =
      if 1 ≤ d ∧ d ≤ s then
        ∑ i ∈ Finset.Icc 0 d, d.choose i *
          ∑ k ∈ Finset.range (s + min i (d - i) - d + 1), (n - d).choose k
      else if s < d ∧ d ≤ 2 * s then
        ∑ i ∈ Finset.Icc (d - s) s, d.choose i *
          ∑ k ∈ Finset.range (s + min i (d - i) - d + 1), (n - d).choose k
      else
        0 := by
  rfl

/-- General $q$-ary pairwise substitution-ball intersection volume $\xi^{q,n}_{d,s}$ for
$1 \le d \le 2s$ (and $0$ otherwise). -/
def xi (q n d s : ℕ) : ℕ :=
  if 1 ≤ d ∧ d ≤ s then
    ∑ i ∈ Finset.Icc 0 d, ∑ j ∈ Finset.Icc 0 (d - i),
      d.choose i * (d - i).choose j * eta q n d s i j
  else if s < d ∧ d ≤ 2 * s then
    ∑ i ∈ Finset.Icc (d - s) s, ∑ j ∈ Finset.Icc (d - s) (d - i),
      d.choose i * (d - i).choose j * eta q n d s i j
  else
    0

theorem xi_def (q n d s : ℕ) :
    xi q n d s =
      if 1 ≤ d ∧ d ≤ s then
        ∑ i ∈ Finset.Icc 0 d, ∑ j ∈ Finset.Icc 0 (d - i),
          d.choose i * (d - i).choose j * eta q n d s i j
      else if s < d ∧ d ≤ 2 * s then
        ∑ i ∈ Finset.Icc (d - s) s, ∑ j ∈ Finset.Icc (d - s) (d - i),
          d.choose i * (d - i).choose j * eta q n d s i j
      else
        0 := by
  rfl

/-- At $q = 2$, the general $q$-ary formula $\xi^{q,n}_{d,s}$ specializes to the binary formula
$\xi^{2,n}_{d,s}$ via $0^{d - i - j} = \delta_{j, d - i}$. -/
theorem xi_two_eq_xiTwo (n d s : ℕ) :
    xi 2 n d s = xiTwo n d s := by
  rw [xi_def, xiTwo_def]
  split_ifs with h1 h2
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [Finset.sum_eq_single (d - i)]
    · simp [eta_def]
    · intro j hj hne
      rw [Finset.mem_Icc] at hj
      have hpos : d - i - j ≠ 0 := by omega
      simp [eta_def, zero_pow hpos]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩)
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [Finset.sum_eq_single (d - i)]
    · simp [eta_def]
    · intro j hj hne
      rw [Finset.mem_Icc] at hj
      have hpos : d - i - j ≠ 0 := by omega
      simp [eta_def, zero_pow hpos]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  · rfl

end Papers.arxiv_2601_07547
