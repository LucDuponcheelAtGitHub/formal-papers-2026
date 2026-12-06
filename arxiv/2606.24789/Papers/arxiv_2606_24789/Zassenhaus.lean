module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juul Sanders, Sebastiaan Brand, Arend-Jan
   Quist, Tim Coopmans, "Faster algorithm for achieving minimal-size quantum decision diagrams",
   arXiv:2606.24789, https://arxiv.org/abs/2606.24789. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Echelon.Basic
public import Papers.arxiv_2606_24789.HighDeterminism

import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Three-Register Zassenhaus Algorithm and Minimal-Vector Reduction (`arXiv:2606.24789`)

This module formalizes Section 3.2 (`sec:hd-alg-min-high-label`, `main.tex` lines 546–633) of
*Faster algorithm for achieving minimal-size quantum decision diagrams* (`arXiv:2606.24789`):
the three-register Zassenhaus matrix over signed Pauli words, Gaussian elimination on the left
register to row-echelon form (`Matrix.IsRowEchelon`), Properties (i) and (ii), the Zassenhaus
kernel/intersection property (reused in Section 3.3), the downward minimal-vector reduction
algorithm solving Eq. (3) (`eq:minimal-objective`), the single-child $O(n\lvert S_0\rvert) \le
O(n^2)$ reduction, and explicit operation-count upper bounds.

## Main definitions

* `Papers.arxiv_2606_24789.ZassenhausRow`: three-register row `(left, mid, right)` with
  row addition `ZassenhausRow.add` (`main.tex` line 570).
* `Papers.arxiv_2606_24789.initZassenhaus`: initial three-register Zassenhaus matrix $M$
  from stabilizer generating lists $S_0, S_1$ (`main.tex` line 568).
* `Papers.arxiv_2606_24789.zassenhausElim`: executable column-by-column Gaussian elimination
  producing `(pivots, zeros)` with left register in row-echelon form (`Matrix.IsRowEchelon`).
* `Papers.arxiv_2606_24789.minimizeWithPivots`, `Papers.arxiv_2606_24789.zassenhausMinimize`,
  `Papers.arxiv_2606_24789.singleChildMinimize`: downward minimal-vector reduction algorithms
  solving Eq. (3) (`eq:minimal-objective`).

## Main results

* `Papers.arxiv_2606_24789.zassenhausElim_isRowEchelon`: the left register of $M'$ is in
  Mathlib `Matrix.IsRowEchelon`.
* `Papers.arxiv_2606_24789.zassenhausElim_valid` (Property (ii), `main.tex:580–582`): every
  row $(k, g, h)$ of $M'$ satisfies $g \in G_0$, $h \in G_1$, and $k = \mathsf{revbin}(g \cdot h)$.
* `Papers.arxiv_2606_24789.zassenhausElim_left_linearIndependent` and
  `Papers.arxiv_2606_24789.zassenhausElim_left_span` (Property (i), `main.tex:575–577`):
  nonzero left registers of $M'$ form a linearly independent basis of
  $\langle \mathsf{revbin}(g \cdot h) \mid g \in G_0, h \in G_1\rangle$.
* `Papers.arxiv_2606_24789.zassenhausElim_zeros_generate_inter` (Section 3.3, `main.tex:674`):
  the zero-left rows of $M'$ generate $\{g \in G_0 \mid \exists \gamma \in \{\pm 1\},\,
  \gamma g \in G_1\}$.
* `Papers.arxiv_2606_24789.zassenhausMinimize_correct` and
  `Papers.arxiv_2606_24789.singleChildMinimize_correct`: exact optimality for Eq. (3)
  (`eq:minimal-objective`), plus `zassenhausElim_rowOps_le` ($O((|S_0|+|S_1|)^2)$ row ops,
  $O(n(|S_0|+|S_1|)^2) \le O(n^3)$ bit ops) and `singleChildMinimize_correct`
  ($\lvert S_0\rvert \le n$ row ops, $O(n^2)$ bit ops).
-/

public section

open Finset InformationTheory.Coding Matrix

namespace Papers.arxiv_2606_24789

/-! ### 1. Three-register Zassenhaus rows and validity invariant -/

private lemma zmod2_cases' (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zmod2_add_self' (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  revert a h; decide

private lemma vec_add_self {d : ℕ} (v : Fin d → ZMod 2) : v + v = 0 :=
  funext fun j ↦ zmod2_add_self' (v j)

/-- A three-register Zassenhaus row `(left, mid, right)` (`main.tex` lines 568–571):
`left` is a length-$2n$ binary vector, `mid` lies in $\langle S_0\rangle$, and `right` lies in
$\langle S_1\rangle$. -/
@[ext]
structure ZassenhausRow (n : ℕ) where
  /-- Left register: length-$2n$ binary vector $\mathsf{revbin}(\mathsf{word}(\cdot))$. -/
  left : Fin (2 * n) → ZMod 2
  /-- Middle register: Pauli stabilizer from $G_0 = \langle S_0\rangle$. -/
  mid : PauliOp (Fin n)
  /-- Right register: Pauli stabilizer from $G_1 = \langle S_1\rangle$. -/
  right : PauliOp (Fin n)

namespace ZassenhausRow

/-- Identity Zassenhaus row `(0, +I, +I)`. -/
def zero (n : ℕ) : ZassenhausRow n := ⟨0, 1, 1⟩

@[simp] theorem left_zero (n : ℕ) : (zero n).left = 0 := by rfl

@[simp] theorem mid_zero (n : ℕ) : (zero n).mid = 1 := by rfl

@[simp] theorem right_zero (n : ℕ) : (zero n).right = 1 := by rfl

/-- Row addition (`main.tex` line 570):
`(k, g, h) + (k', g', h') = (k ⊕ k', g' * g, h * h')`. -/
def add {n : ℕ} (r₁ r₂ : ZassenhausRow n) : ZassenhausRow n :=
  ⟨r₁.left + r₂.left, r₂.mid * r₁.mid, r₁.right * r₂.right⟩

@[simp] theorem left_add {n : ℕ} (r₁ r₂ : ZassenhausRow n) :
    (r₁.add r₂).left = r₁.left + r₂.left := by rfl

@[simp] theorem mid_add {n : ℕ} (r₁ r₂ : ZassenhausRow n) :
    (r₁.add r₂).mid = r₂.mid * r₁.mid := by rfl

@[simp] theorem right_add {n : ℕ} (r₁ r₂ : ZassenhausRow n) :
    (r₁.add r₂).right = r₁.right * r₂.right := by rfl

@[simp] theorem zero_add {n : ℕ} (r : ZassenhausRow n) : (zero n).add r = r := by
  cases r; apply ZassenhausRow.ext <;> simp

@[simp] theorem add_zero {n : ℕ} (r : ZassenhausRow n) : r.add (zero n) = r := by
  cases r; apply ZassenhausRow.ext <;> simp

theorem add_assoc {n : ℕ} (r₁ r₂ r₃ : ZassenhausRow n) :
    (r₁.add r₂).add r₃ = r₁.add (r₂.add r₃) := by
  apply ZassenhausRow.ext <;> simp [_root_.add_assoc, _root_.mul_assoc]

/-- Row validity invariant (**Property (ii)**, `main.tex:580–582`):
`r.mid ∈ G₀.stabilizer`, `r.right ∈ G₁.stabilizer`, and
`r.left = (PauliWord.ofPauliOp (r.mid * r.right)).revbinZMod`. -/
def IsValid {n : ℕ} (G₀ G₁ : StabilizerCode (Fin n)) (r : ZassenhausRow n) : Prop :=
  r.mid ∈ G₀.stabilizer ∧ r.right ∈ G₁.stabilizer ∧
    r.left = (PauliWord.ofPauliOp (r.mid * r.right)).revbinZMod

theorem isValid_iff {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)} {r : ZassenhausRow n} :
    r.IsValid G₀ G₁ ↔
      r.mid ∈ G₀.stabilizer ∧ r.right ∈ G₁.stabilizer ∧
        r.left = (PauliWord.ofPauliOp (r.mid * r.right)).revbinZMod := Iff.rfl

theorem isValid_zero {n : ℕ} (G₀ G₁ : StabilizerCode (Fin n)) :
    (zero n).IsValid G₀ G₁ :=
  ⟨G₀.stabilizer.one_mem, G₁.stabilizer.one_mem, by simp⟩

/-- **Property (ii) induction step (`main.tex:580–582`)**: `IsValid` is closed under row addition.
-/
theorem isValid_add {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)} {r₁ r₂ : ZassenhausRow n}
    (h₁ : r₁.IsValid G₀ G₁) (h₂ : r₂.IsValid G₀ G₁) : (r₁.add r₂).IsValid G₀ G₁ := by
  refine ⟨G₀.stabilizer.mul_mem h₂.1 h₁.1, G₁.stabilizer.mul_mem h₁.2.1 h₂.2.1, ?_⟩
  rw [left_add, mid_add, right_add, h₁.2.2, h₂.2.2]
  simp only [PauliWord.ofPauliOp_mul, PauliWord.revbinZMod_add]
  abel

/-- Row addition is commutative on valid rows (`main.tex` line 571), since stabilizer groups are
abelian. -/
theorem add_comm_of_isValid {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)} {r₁ r₂ : ZassenhausRow n}
    (h₁ : r₁.IsValid G₀ G₁) (h₂ : r₂.IsValid G₀ G₁) : r₁.add r₂ = r₂.add r₁ := by
  apply ZassenhausRow.ext
  · exact _root_.add_comm r₁.left r₂.left
  · exact (G₀.comm_stabilizer h₂.1 h₁.1).eq
  · exact (G₁.comm_stabilizer h₁.2.1 h₂.2.1).eq

/-- Every valid row is self-inverse under `add` (`r.add r = zero`). -/
theorem add_self_of_isValid {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)} {r : ZassenhausRow n}
    (hr : r.IsValid G₀ G₁) : r.add r = zero n := by
  apply ZassenhausRow.ext
  · exact vec_add_self r.left
  · exact G₀.mul_self_eq_one hr.1
  · exact G₁.mul_self_eq_one hr.2.1

theorem add_cancel_left_of_isValid {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)}
    {p r : ZassenhausRow n} (hp : p.IsValid G₀ G₁) : p.add (p.add r) = r := by
  rw [← add_assoc, add_self_of_isValid hp, zero_add]

end ZassenhausRow

/-! ### 2. Row span and initial Zassenhaus matrix -/

/-- Additive closure (row span) of a list of Zassenhaus rows under `ZassenhausRow.add`. -/
inductive InRowSpan {n : ℕ} (rows : List (ZassenhausRow n)) : ZassenhausRow n → Prop
  | zero : InRowSpan rows (ZassenhausRow.zero n)
  | mem {r : ZassenhausRow n} : r ∈ rows → InRowSpan rows r
  | add {r₁ r₂ : ZassenhausRow n} :
      InRowSpan rows r₁ → InRowSpan rows r₂ → InRowSpan rows (r₁.add r₂)

theorem inRowSpan_mono {n : ℕ} {rows₁ rows₂ : List (ZassenhausRow n)} {r : ZassenhausRow n}
    (hsub : ∀ x ∈ rows₁, InRowSpan rows₂ x) (hr : InRowSpan rows₁ r) : InRowSpan rows₂ r := by
  induction hr with
  | zero => exact .zero
  | mem hx => exact hsub _ hx
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂

theorem isValid_of_inRowSpan {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)}
    {rows : List (ZassenhausRow n)} (hvalid : ∀ r ∈ rows, r.IsValid G₀ G₁)
    {r : ZassenhausRow n} (hr : InRowSpan rows r) : r.IsValid G₀ G₁ := by
  induction hr with
  | zero => exact ZassenhausRow.isValid_zero G₀ G₁
  | mem hx => exact hvalid _ hx
  | add _ _ ih₁ ih₂ => exact ZassenhausRow.isValid_add ih₁ ih₂

private lemma left_eq_zero_of_inRowSpan {n : ℕ} {rows : List (ZassenhausRow n)}
    (hzero : ∀ r ∈ rows, r.left = 0) {r : ZassenhausRow n} (hr : InRowSpan rows r) :
    r.left = 0 := by
  induction hr with
  | zero => rfl
  | mem hx => exact hzero _ hx
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Initial three-register Zassenhaus matrix $M$ (`main.tex` line 568):
rows `(revbin(g), g, +I)` for $g \in S_0$ followed by `(revbin(h), +I, h)` for $h \in S_1$. -/
def initZassenhaus {n : ℕ} (S₀ S₁ : List (PauliOp (Fin n))) : List (ZassenhausRow n) :=
  (S₀.map fun g ↦ ⟨(PauliWord.ofPauliOp g).revbinZMod, g, 1⟩) ++
    (S₁.map fun h ↦ ⟨(PauliWord.ofPauliOp h).revbinZMod, 1, h⟩)

theorem length_initZassenhaus {n : ℕ} (S₀ S₁ : List (PauliOp (Fin n))) :
    (initZassenhaus S₀ S₁).length = S₀.length + S₁.length := by
  simp [initZassenhaus]

theorem isValid_initZassenhaus {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)}
    {S₀ S₁ : List (PauliOp (Fin n))}
    (hS₀ : ∀ g ∈ S₀, g ∈ G₀.stabilizer) (hS₁ : ∀ h ∈ S₁, h ∈ G₁.stabilizer) :
    ∀ r ∈ initZassenhaus S₀ S₁, r.IsValid G₀ G₁ := by
  intro r hr
  simp only [initZassenhaus, List.mem_append, List.mem_map] at hr
  rcases hr with ⟨g, hg, rfl⟩ | ⟨h, hh, rfl⟩
  · exact ⟨hS₀ g hg, G₁.stabilizer.one_mem, by simp⟩
  · exact ⟨G₀.stabilizer.one_mem, hS₁ h hh, by simp⟩

/-- If $S_0$ generates $G_0$ and $S_1$ generates $G_1$, then `InRowSpan (initZassenhaus S₀ S₁)`
coincides exactly with `ZassenhausRow.IsValid G₀ G₁`. -/
theorem inRowSpan_initZassenhaus_iff {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)}
    {S₀ S₁ : List (PauliOp (Fin n))}
    (hgen₀ : Subgroup.closure {g | g ∈ S₀} = G₀.stabilizer)
    (hgen₁ : Subgroup.closure {h | h ∈ S₁} = G₁.stabilizer)
    {r : ZassenhausRow n} :
    InRowSpan (initZassenhaus S₀ S₁) r ↔ r.IsValid G₀ G₁ := by
  have hS₀ : ∀ g ∈ S₀, g ∈ G₀.stabilizer := fun g hg ↦
    hgen₀ ▸ Subgroup.subset_closure hg
  have hS₁ : ∀ h ∈ S₁, h ∈ G₁.stabilizer := fun h hh ↦
    hgen₁ ▸ Subgroup.subset_closure hh
  have hzero_mk : (⟨0, 1, 1⟩ : ZassenhausRow n) = ZassenhausRow.zero n := rfl
  constructor
  · exact isValid_of_inRowSpan (isValid_initZassenhaus hS₀ hS₁)
  · rintro ⟨hg, hh, hleft⟩
    have hmid : InRowSpan (initZassenhaus S₀ S₁)
        ⟨(PauliWord.ofPauliOp r.mid).revbinZMod, r.mid, 1⟩ := by
      rw [← hgen₀] at hg
      refine Subgroup.closure_induction (p := fun g _ ↦
        InRowSpan (initZassenhaus S₀ S₁) ⟨(PauliWord.ofPauliOp g).revbinZMod, g, 1⟩)
        ?_ ?_ ?_ ?_ hg
      · intro g hg_mem
        exact InRowSpan.mem (List.mem_append_left _ (List.mem_map.mpr ⟨g, hg_mem, rfl⟩))
      · rw [PauliWord.ofPauliOp_one, PauliWord.revbinZMod_zero, hzero_mk]
        exact InRowSpan.zero
      · intro g₁ g₂ _ _ ih₁ ih₂
        have hadd := InRowSpan.add ih₂ ih₁
        have heq : (⟨(PauliWord.ofPauliOp g₂).revbinZMod, g₂, 1⟩ : ZassenhausRow n).add
            ⟨(PauliWord.ofPauliOp g₁).revbinZMod, g₁, 1⟩ =
            ⟨(PauliWord.ofPauliOp (g₁ * g₂)).revbinZMod, g₁ * g₂, 1⟩ := by
          apply ZassenhausRow.ext
          · simp [PauliWord.ofPauliOp_mul, PauliWord.revbinZMod_add, add_comm]
          · rfl
          · simp
        rwa [heq] at hadd
      · intro g hg_cl ih
        have hg_stab : g ∈ G₀.stabilizer := hgen₀ ▸ hg_cl
        simpa [G₀.inv_eq_self hg_stab] using ih
    have hright : InRowSpan (initZassenhaus S₀ S₁)
        ⟨(PauliWord.ofPauliOp r.right).revbinZMod, 1, r.right⟩ := by
      rw [← hgen₁] at hh
      refine Subgroup.closure_induction (p := fun h _ ↦
        InRowSpan (initZassenhaus S₀ S₁) ⟨(PauliWord.ofPauliOp h).revbinZMod, 1, h⟩)
        ?_ ?_ ?_ ?_ hh
      · intro h hh_mem
        exact InRowSpan.mem (List.mem_append_right _ (List.mem_map.mpr ⟨h, hh_mem, rfl⟩))
      · rw [PauliWord.ofPauliOp_one, PauliWord.revbinZMod_zero, hzero_mk]
        exact InRowSpan.zero
      · intro h₁ h₂ _ _ ih₁ ih₂
        have hadd := InRowSpan.add ih₁ ih₂
        have heq : (⟨(PauliWord.ofPauliOp h₁).revbinZMod, 1, h₁⟩ : ZassenhausRow n).add
            ⟨(PauliWord.ofPauliOp h₂).revbinZMod, 1, h₂⟩ =
            ⟨(PauliWord.ofPauliOp (h₁ * h₂)).revbinZMod, 1, h₁ * h₂⟩ := by
          apply ZassenhausRow.ext
          · simp [PauliWord.ofPauliOp_mul, PauliWord.revbinZMod_add]
          · simp
          · rfl
        rwa [heq] at hadd
      · intro h hh_cl ih
        have hh_stab : h ∈ G₁.stabilizer := hgen₁ ▸ hh_cl
        simpa [G₁.inv_eq_self hh_stab] using ih
    have hcomb := InRowSpan.add hmid hright
    have heq : (⟨(PauliWord.ofPauliOp r.mid).revbinZMod, r.mid, 1⟩ : ZassenhausRow n).add
        ⟨(PauliWord.ofPauliOp r.right).revbinZMod, 1, r.right⟩ = r := by
      apply ZassenhausRow.ext
      · simp [hleft, PauliWord.ofPauliOp_mul, PauliWord.revbinZMod_add]
      · simp
      · simp
    rwa [heq] at hcomb

/-! ### 3. Leading entries and executable Gaussian elimination (`zassenhausElim`) -/

/-- Column `c` is the leading (leftmost nonzero) entry of binary vector `v : Fin d → ZMod 2`. -/
def IsLeadingCol {d : ℕ} (v : Fin d → ZMod 2) (c : Fin d) : Prop :=
  v c = 1 ∧ ∀ j : Fin d, j < c → v j = 0

theorem isLeadingCol_iff {d : ℕ} (v : Fin d → ZMod 2) (c : Fin d) :
    IsLeadingCol v c ↔ v c = 1 ∧ ∀ j : Fin d, j < c → v j = 0 := Iff.rfl

/-- Split a list at the first element satisfying `p`. -/
def splitFirst {α : Type*} (p : α → Bool) : List α → Option (List α × α × List α)
  | [] => none
  | a :: t =>
    if p a then some ([], a, t)
    else
      match splitFirst p t with
      | none => none
      | some (b, x, aft) => some (a :: b, x, aft)

private lemma splitFirst_none {α : Type*} {p : α → Bool} {l : List α}
    (h : splitFirst p l = none) : ∀ x ∈ l, p x = false := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    simp only [splitFirst] at h
    cases hpa : p a
    · simp only [hpa, Bool.false_eq_true, ↓reduceIte] at h
      cases hs : splitFirst p t with
      | none =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact hpa
        · exact ih hs x hxt
      | some res => simp [hs] at h
    · simp [hpa] at h

private lemma splitFirst_some {α : Type*} {p : α → Bool} {l bef aft : List α} {x : α}
    (h : splitFirst p l = some (bef, x, aft)) :
    l = bef ++ x :: aft ∧ p x = true ∧ ∀ y ∈ bef, p y = false := by
  induction l generalizing bef with
  | nil => simp [splitFirst] at h
  | cons a t ih =>
    simp only [splitFirst] at h
    cases hpa : p a
    · simp only [hpa, Bool.false_eq_true, ↓reduceIte] at h
      cases hs : splitFirst p t with
      | none => simp [hs] at h
      | some res =>
        rcases res with ⟨b', x', aft'⟩
        simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        obtain ⟨hl, hpx, hbef⟩ := ih hs
        refine ⟨by simp [hl], hpx, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hpa
        · exact hbef y hy'
    · simp only [hpa, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, hpa, fun _ hy ↦ by cases hy⟩

/-- Single column-elimination step at column `col : Fin (2 * n)`, returning updated
`(pivots, rest)` together with the number of row additions performed at this column. -/
def elimStep {n : ℕ} (col : Fin (2 * n))
    (st : List (Fin (2 * n) × ZassenhausRow n) × List (ZassenhausRow n) × ℕ) :
    List (Fin (2 * n) × ZassenhausRow n) × List (ZassenhausRow n) × ℕ :=
  let (pivots, rest, ops) := st
  match splitFirst (fun r ↦ decide (r.left col = 1)) rest with
  | none => (pivots, rest, ops)
  | some (bef, p, aft) =>
    let aft' := aft.map fun r ↦ if r.left col = 1 then p.add r else r
    (pivots ++ [(col, p)], bef ++ aft', ops + aft.length)

/-- Column-by-column Gaussian elimination on the left register over columns `0, ..., k - 1`. -/
def elimAux {n : ℕ} (rows : List (ZassenhausRow n)) :
    (k : ℕ) → k ≤ 2 * n →
      List (Fin (2 * n) × ZassenhausRow n) × List (ZassenhausRow n) × ℕ
  | 0, _ => ([], rows, 0)
  | k + 1, hk => elimStep ⟨k, by omega⟩ (elimAux rows k (by omega))

/-- Full three-register Zassenhaus Gaussian elimination (`main.tex` lines 568–572), returning
`(pivots, zeros)` where `pivots` holds `(pivotCol, row)` in strictly increasing column order and
`zeros` holds all rows with zero left register. -/
def zassenhausElim {n : ℕ} (rows : List (ZassenhausRow n)) :
    List (Fin (2 * n) × ZassenhausRow n) × List (ZassenhausRow n) :=
  let res := elimAux rows (2 * n) le_rfl
  (res.1, res.2.1)

/-- Exact count of row additions executed by `zassenhausElim`. -/
def zassenhausElimRowOps {n : ℕ} (rows : List (ZassenhausRow n)) : ℕ :=
  (elimAux rows (2 * n) le_rfl).2.2

/-- Combined row-echelon matrix rows $M'$ (nonzero-left pivot rows followed by zero-left rows). -/
def zassenhausMatrixRows {n : ℕ} (rows : List (ZassenhausRow n)) : List (ZassenhausRow n) :=
  let (pivs, zs) := zassenhausElim rows
  pivs.map Prod.snd ++ zs

/-- Loop invariant for `elimAux` after eliminating columns `< k`. -/
private structure ElimInv {n : ℕ} (G₀ G₁ : StabilizerCode (Fin n))
    (init : List (ZassenhausRow n)) (k : ℕ)
    (pivs : List (Fin (2 * n) × ZassenhausRow n)) (rest : List (ZassenhausRow n))
    (ops : ℕ) : Prop where
  pivs_lt : ∀ p ∈ pivs, p.1.val < k
  pivs_strict : (pivs.map Prod.fst).Pairwise (· < ·)
  pivs_lead : ∀ p ∈ pivs, IsLeadingCol p.2.left p.1
  rest_zero : ∀ r ∈ rest, ∀ j : Fin (2 * n), j.val < k → r.left j = 0
  all_valid : ∀ r ∈ pivs.map Prod.snd ++ rest, r.IsValid G₀ G₁
  span_eq : ∀ r, InRowSpan (pivs.map Prod.snd ++ rest) r ↔ InRowSpan init r
  len_eq : pivs.length + rest.length = init.length
  ops_le : ops ≤ pivs.length * init.length

private lemma elimStep_preserves {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)}
    {init : List (ZassenhausRow n)} {k : ℕ} (hk : k < 2 * n)
    {pivs : List (Fin (2 * n) × ZassenhausRow n)} {rest : List (ZassenhausRow n)} {ops : ℕ}
    (hinv : ElimInv G₀ G₁ init k pivs rest ops) :
    let res := elimStep ⟨k, hk⟩ (pivs, rest, ops)
    ElimInv G₀ G₁ init (k + 1) res.1 res.2.1 res.2.2 := by
  set col : Fin (2 * n) := ⟨k, hk⟩
  dsimp only [elimStep]
  cases hs : splitFirst (fun r : ZassenhausRow n ↦ decide (r.left col = 1)) rest with
  | none =>
    have hnone := splitFirst_none hs
    refine ⟨?_, hinv.pivs_strict, hinv.pivs_lead, ?_, hinv.all_valid, hinv.span_eq,
      hinv.len_eq, hinv.ops_le⟩
    · intro p hp; exact Nat.lt_succ_of_lt (hinv.pivs_lt p hp)
    · intro r hr j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact hinv.rest_zero r hr j hlt
      · have hjcol : j = col := Fin.ext heq
        rw [hjcol]
        have hf := hnone r hr
        simp only [decide_eq_false_iff_not] at hf
        by_contra hne
        exact hf (zmod2_eq_one_of_ne_zero hne)
  | some triple =>
    rcases triple with ⟨bef, p, aft⟩
    obtain ⟨hrest_eq, hp1_dec, hbef_zero⟩ := splitFirst_some hs
    have hp1 : p.left col = 1 := of_decide_eq_true hp1_dec
    have hp_mem_rest : p ∈ rest := by rw [hrest_eq]; simp
    have hp_valid : p.IsValid G₀ G₁ :=
      hinv.all_valid p (List.mem_append_right _ hp_mem_rest)
    set aft' := aft.map fun r ↦ if r.left col = 1 then p.add r else r
    have hmem_bef : ∀ r ∈ bef, r ∈ rest := fun r hr ↦ by rw [hrest_eq]; simp [hr]
    have hmem_aft : ∀ r ∈ aft, r ∈ rest := fun r hr ↦ by rw [hrest_eq]; simp [hr]
    have hlen_inv := hinv.len_eq
    have hops_inv := hinv.ops_le
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact Nat.lt_succ_of_lt (hinv.pivs_lt q hq)
      · rw [List.mem_singleton] at hq; rw [hq]; simp [col]
    · rw [List.map_append, List.map_singleton, List.pairwise_append]
      refine ⟨hinv.pivs_strict, List.pairwise_singleton _ _, ?_⟩
      intro c hc c' hc'
      rw [List.mem_singleton] at hc'; subst hc'
      rcases List.mem_map.mp hc with ⟨q, hq, rfl⟩
      exact hinv.pivs_lt q hq
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hinv.pivs_lead q hq
      · rw [List.mem_singleton] at hq; subst hq
        exact ⟨hp1, fun j hj ↦ hinv.rest_zero p hp_mem_rest j hj⟩
    · intro r hr j hj
      rcases List.mem_append.mp hr with hrb | hra
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact hinv.rest_zero r (hmem_bef r hrb) j hlt
        · have hjcol : j = col := Fin.ext heq
          rw [hjcol]
          have hf := hbef_zero r hrb
          simp only [decide_eq_false_iff_not] at hf
          by_contra hne
          exact hf (zmod2_eq_one_of_ne_zero hne)
      · rcases List.mem_map.mp hra with ⟨r₀, hr₀, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · split_ifs
          · simp [hinv.rest_zero p hp_mem_rest j hlt, hinv.rest_zero r₀ (hmem_aft r₀ hr₀) j hlt]
          · exact hinv.rest_zero r₀ (hmem_aft r₀ hr₀) j hlt
        · have hjcol : j = col := Fin.ext heq
          rw [hjcol]
          split_ifs with h1
          · simp [hp1, h1, zmod2_add_self']
          · by_contra hne
            exact h1 (zmod2_eq_one_of_ne_zero hne)
    · intro r hr
      simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hr
      rcases hr with (hr | rfl) | (hr | hr)
      · exact hinv.all_valid r (List.mem_append_left _ hr)
      · exact hp_valid
      · exact hinv.all_valid r (List.mem_append_right _ (hmem_bef r hr))
      · rcases List.mem_map.mp hr with ⟨r₀, hr₀, rfl⟩
        have hr₀_v : r₀.IsValid G₀ G₁ :=
          hinv.all_valid r₀ (List.mem_append_right _ (hmem_aft r₀ hr₀))
        split_ifs
        · exact ZassenhausRow.isValid_add hp_valid hr₀_v
        · exact hr₀_v
    · intro r
      rw [← hinv.span_eq r]
      set Lold := pivs.map Prod.snd ++ rest
      set Lnew := (pivs ++ [(col, p)]).map Prod.snd ++ (bef ++ aft')
      constructor
      · apply inRowSpan_mono
        intro x hx
        simp only [Lnew, List.map_append, List.map_singleton, List.mem_append,
          List.mem_singleton] at hx
        rcases hx with (hx | rfl) | (hx | hx)
        · exact InRowSpan.mem (List.mem_append_left _ hx)
        · exact InRowSpan.mem (List.mem_append_right _ hp_mem_rest)
        · exact InRowSpan.mem (List.mem_append_right _ (hmem_bef x hx))
        · rcases List.mem_map.mp hx with ⟨r₀, hr₀, rfl⟩
          split_ifs
          · exact InRowSpan.add (InRowSpan.mem (List.mem_append_right _ hp_mem_rest))
              (InRowSpan.mem (List.mem_append_right _ (hmem_aft r₀ hr₀)))
          · exact InRowSpan.mem (List.mem_append_right _ (hmem_aft r₀ hr₀))
      · apply inRowSpan_mono
        intro x hx
        have hp_new : p ∈ Lnew := by simp [Lnew]
        rcases List.mem_append.mp hx with hx | hx
        · exact InRowSpan.mem (by simp [Lnew, hx])
        · rw [hrest_eq] at hx
          rcases List.mem_append.mp hx with hxb | hxa
          · exact InRowSpan.mem (by simp [Lnew, hxb])
          · rcases List.mem_cons.mp hxa with rfl | hxa'
            · exact InRowSpan.mem hp_new
            · by_cases h1 : x.left col = 1
              · have hpx_new : p.add x ∈ Lnew := by
                  simp only [Lnew, List.map_append, List.map_singleton, List.mem_append, aft',
                    List.mem_map]
                  exact Or.inr (Or.inr ⟨x, hxa', by simp [h1]⟩)
                have hrec := InRowSpan.add (InRowSpan.mem hp_new) (InRowSpan.mem hpx_new)
                rwa [ZassenhausRow.add_cancel_left_of_isValid hp_valid] at hrec
              · have hx_new : x ∈ Lnew := by
                  simp only [Lnew, List.map_append, List.map_singleton, List.mem_append, aft',
                    List.mem_map]
                  exact Or.inr (Or.inr ⟨x, hxa', by simp [h1]⟩)
                exact InRowSpan.mem hx_new
    · have hlen_rest : rest.length = bef.length + 1 + aft.length := by
        rw [hrest_eq]; simp; omega
      simp only [List.length_append, List.length_singleton, List.length_map]
      omega
    · have haft_le : aft.length ≤ init.length := by
        have hlen_rest : rest.length = bef.length + 1 + aft.length := by
          rw [hrest_eq]; simp; omega
        omega
      simp only [List.length_append, List.length_singleton]
      have hmul : (pivs.length + 1) * init.length = pivs.length * init.length + init.length := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

private lemma elimAux_inv {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)}
    {init : List (ZassenhausRow n)} (hvalid : ∀ r ∈ init, r.IsValid G₀ G₁)
    (k : ℕ) (hk : k ≤ 2 * n) :
    let res := elimAux init k hk
    ElimInv G₀ G₁ init k res.1 res.2.1 res.2.2 := by
  induction k with
  | zero =>
    dsimp only [elimAux]
    exact ⟨(fun _ h ↦ by cases h), List.Pairwise.nil, (fun _ h ↦ by cases h),
      (fun _ _ _ hj ↦ by omega), (by simpa using hvalid), (fun _ ↦ by simp),
      (by simp), (by simp)⟩
  | succ k ih =>
    exact elimStep_preserves (by omega) (ih (by omega))

/-! ### 4. Main correctness theorems for `zassenhausElim` (Properties (i), (ii), REF, Kernel) -/

/-- **Property (ii) (`main.tex` lines 580–582)**: every row `(k, g, h)` of the eliminated
Zassenhaus matrix satisfies $g \in G_0$, $h \in G_1$, and $k = \mathsf{revbin}(g \cdot h)$. -/
theorem zassenhausElim_valid {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)}
    {rows : List (ZassenhausRow n)} (hvalid : ∀ r ∈ rows, r.IsValid G₀ G₁) :
    ∀ r ∈ zassenhausMatrixRows rows, r.IsValid G₀ G₁ :=
  (elimAux_inv hvalid (2 * n) le_rfl).all_valid

theorem zassenhausElim_pivots_strict {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)}
    {rows : List (ZassenhausRow n)} (hvalid : ∀ r ∈ rows, r.IsValid G₀ G₁) :
    ((zassenhausElim rows).1.map Prod.fst).Pairwise (· < ·) :=
  (elimAux_inv hvalid (2 * n) le_rfl).pivs_strict

theorem zassenhausElim_pivots_lead {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)}
    {rows : List (ZassenhausRow n)} (hvalid : ∀ r ∈ rows, r.IsValid G₀ G₁) :
    ∀ p ∈ (zassenhausElim rows).1, IsLeadingCol p.2.left p.1 :=
  (elimAux_inv hvalid (2 * n) le_rfl).pivs_lead

theorem zassenhausElim_zeros_left {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)}
    {rows : List (ZassenhausRow n)} (hvalid : ∀ r ∈ rows, r.IsValid G₀ G₁) :
    ∀ r ∈ (zassenhausElim rows).2, r.left = 0 := by
  intro r hr
  ext j
  exact (elimAux_inv hvalid (2 * n) le_rfl).rest_zero r hr j j.isLt

theorem zassenhausElim_span_eq {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)}
    {rows : List (ZassenhausRow n)} (hvalid : ∀ r ∈ rows, r.IsValid G₀ G₁) :
    ∀ r, InRowSpan (zassenhausMatrixRows rows) r ↔ InRowSpan rows r :=
  (elimAux_inv hvalid (2 * n) le_rfl).span_eq

/-- **Operation-count bound (`main.tex` line 627)**: the number of row additions executed by
`zassenhausElim` is at most `rows.length ^ 2` (and since each row addition touches `O(n)`
coordinates, total work is $O(n \cdot (\lvert S_0\rvert + \lvert S_1\rvert)^2) \le O(n^3)$). -/
theorem zassenhausElim_rowOps_le {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)}
    {rows : List (ZassenhausRow n)} (hvalid : ∀ r ∈ rows, r.IsValid G₀ G₁) :
    zassenhausElimRowOps rows ≤ rows.length * rows.length := by
  have hinv := elimAux_inv hvalid (2 * n) le_rfl
  have hp : (elimAux rows (2 * n) le_rfl).1.length ≤ rows.length := by
    have := hinv.len_eq; omega
  exact le_trans hinv.ops_le (Nat.mul_le_mul_right rows.length hp)

/-- **Row-echelon form theorem (`main.tex` line 570)**: the left-register matrix of
`zassenhausMatrixRows rows` satisfies Mathlib's `Matrix.IsRowEchelon`. -/
theorem zassenhausElim_isRowEchelon {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)}
    {rows : List (ZassenhausRow n)} (hvalid : ∀ r ∈ rows, r.IsValid G₀ G₁) :
    let M' := zassenhausMatrixRows rows
    (Matrix.of fun (i : Fin M'.length) (j : Fin (2 * n)) ↦ (M'.get i).left j).IsRowEchelon := by
  dsimp only
  set pivs := (zassenhausElim rows).1
  set zs := (zassenhausElim rows).2
  have hM'_def : zassenhausMatrixRows rows = pivs.map Prod.snd ++ zs := rfl
  have hstrict := zassenhausElim_pivots_strict hvalid
  have hlead := zassenhausElim_pivots_lead hvalid
  have hzero := zassenhausElim_zeros_left hvalid
  intro i₁ i₂ hlt j₂ h0
  by_cases hi₂ : i₂.val < pivs.length
  · have hi₁ : i₁.val < pivs.length := lt_trans hlt hi₂
    have hget₁ : (zassenhausMatrixRows rows).get i₁ = (pivs.get ⟨i₁.val, hi₁⟩).2 := by
      simp only [List.get_eq_getElem, hM'_def]
      rw [List.getElem_append_left (by simpa using hi₁), List.getElem_map]
    have hget₂ : (zassenhausMatrixRows rows).get i₂ = (pivs.get ⟨i₂.val, hi₂⟩).2 := by
      simp only [List.get_eq_getElem, hM'_def]
      rw [List.getElem_append_left (by simpa using hi₂), List.getElem_map]
    have hl₁ := hlead _ (List.get_mem pivs ⟨i₁.val, hi₁⟩)
    have hl₂ := hlead _ (List.get_mem pivs ⟨i₂.val, hi₂⟩)
    have hpc_lt : (pivs.get ⟨i₁.val, hi₁⟩).1 < (pivs.get ⟨i₂.val, hi₂⟩).1 := by
      have hpw := List.pairwise_iff_getElem.mp hstrict i₁.val i₂.val
        (by simpa using hi₁) (by simpa using hi₂) hlt
      simpa using hpw
    have hj₂_le : j₂ ≤ (pivs.get ⟨i₁.val, hi₁⟩).1 := by
      by_contra hnot
      have hlt' : (pivs.get ⟨i₁.val, hi₁⟩).1 < j₂ := lt_of_not_ge hnot
      have hzero_p1 := h0 (pivs.get ⟨i₁.val, hi₁⟩).1 hlt'
      simp only [Matrix.of_apply, hget₁] at hzero_p1
      exact one_ne_zero (hl₁.1.symm.trans hzero_p1)
    simp only [Matrix.of_apply, hget₂]
    exact hl₂.2 j₂ (lt_of_le_of_lt hj₂_le hpc_lt)
  · have hlen : (zassenhausMatrixRows rows).length = pivs.length + zs.length := by
      rw [hM'_def]; simp
    have hi₂_sub : i₂.val - pivs.length < zs.length := by have := i₂.isLt; omega
    have hget₂ : (zassenhausMatrixRows rows).get i₂ = zs.get ⟨i₂.val - pivs.length, hi₂_sub⟩ := by
      simp only [List.get_eq_getElem, hM'_def]
      rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hi₂)]
      simp
    simp only [Matrix.of_apply, hget₂]
    exact congrFun (hzero _ (List.get_mem zs ⟨i₂.val - pivs.length, hi₂_sub⟩)) j₂

/-! ### 5. Linear independence, span (Property (i)), and Zassenhaus kernel -/

private lemma left_sum_ne_zero_of_strict {d : ℕ} {l : List (Fin d × (Fin d → ZMod 2))}
    (hstrict : (l.map Prod.fst).Pairwise (· < ·))
    (hlead : ∀ p ∈ l, IsLeadingCol p.2 p.1)
    {c : Fin l.length → ZMod 2} (hne : ∃ i, c i ≠ 0) :
    (∑ i : Fin l.length, c i • (l.get i).2) ≠ 0 := by
  classical
  let s : Finset (Fin l.length) := Finset.univ.filter fun i ↦ c i ≠ 0
  have hs : s.Nonempty := by
    rcases hne with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i₀ := s.min' hs
  have hi₀_mem : i₀ ∈ s := Finset.min'_mem s hs
  have hci₀ : c i₀ = 1 := zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hi₀_mem).2
  set hcol := (l.get i₀).1
  intro hzero
  have hval := congrFun hzero hcol
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
  have hsingle : (∑ i : Fin l.length, c i * (l.get i).2 hcol) =
      c i₀ * (l.get i₀).2 hcol := by
    refine Finset.sum_eq_single i₀ (fun i _ hne' ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
    by_cases hci : c i = 0
    · simp [hci]
    · have hi_mem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
      have hlt : i₀ < i := lt_of_le_of_ne (Finset.min'_le s i hi_mem) hne'.symm
      have hcol_lt : hcol < (l.get i).1 := by
        have hpw := List.pairwise_iff_getElem.mp hstrict i₀.val i.val
          (by simp) (by simp) hlt
        simpa [hcol] using hpw
      have h0 : (l.get i).2 hcol = 0 := (hlead _ (List.get_mem l i)).2 hcol hcol_lt
      rw [h0, mul_zero]
  rw [hsingle, hci₀, one_mul, (hlead _ (List.get_mem l i₀)).1] at hval
  exact one_ne_zero hval

/-- **Property (i), part 1 (`main.tex` lines 575–577)**: the nonzero left-register rows of
`zassenhausElim` are linearly independent over `ZMod 2`. -/
theorem zassenhausElim_left_linearIndependent {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)}
    {rows : List (ZassenhausRow n)} (hvalid : ∀ r ∈ rows, r.IsValid G₀ G₁) :
    let pivs := (zassenhausElim rows).1
    LinearIndependent (ZMod 2) fun i : Fin pivs.length ↦ (pivs.get i).2.left := by
  dsimp only
  set pivs := (zassenhausElim rows).1
  rw [Fintype.linearIndependent_iff]
  intro c hsum i
  by_contra hci
  let l : List (Fin (2 * n) × (Fin (2 * n) → ZMod 2)) := pivs.map fun p ↦ (p.1, p.2.left)
  have hstrict : (l.map Prod.fst).Pairwise (· < ·) := by
    have heq : l.map Prod.fst = pivs.map Prod.fst := by simp [l]
    rw [heq]; exact zassenhausElim_pivots_strict hvalid
  have hlead : ∀ p ∈ l, IsLeadingCol p.2 p.1 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact zassenhausElim_pivots_lead hvalid q hq
  have hlen : l.length = pivs.length := by simp [l]
  let c' : Fin l.length → ZMod 2 := fun j ↦ c (j.cast hlen)
  have hne' : ∃ j, c' j ≠ 0 := ⟨i.cast hlen.symm, by simpa [c'] using hci⟩
  have hne0 := left_sum_ne_zero_of_strict hstrict hlead hne'
  apply hne0
  rw [← hsum]
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun j ↦ ?_
  simp [c', l]

private lemma inRowSpan_append_split {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)}
    {A B : List (ZassenhausRow n)} (hA : ∀ r ∈ A, r.IsValid G₀ G₁)
    (hB : ∀ r ∈ B, r.IsValid G₀ G₁) {r : ZassenhausRow n} (hr : InRowSpan (A ++ B) r) :
    ∃ a b, InRowSpan A a ∧ InRowSpan B b ∧ r = a.add b := by
  induction hr with
  | zero => exact ⟨ZassenhausRow.zero n, ZassenhausRow.zero n, .zero, .zero, by simp⟩
  | mem hx =>
    rcases List.mem_append.mp hx with h | h
    · exact ⟨_, ZassenhausRow.zero n, .mem h, .zero, by simp⟩
    · exact ⟨ZassenhausRow.zero n, _, .zero, .mem h, by simp⟩
  | add _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨a₁, b₁, ha₁, hb₁, rfl⟩
    rcases ih₂ with ⟨a₂, b₂, ha₂, hb₂, rfl⟩
    have ha₂v := isValid_of_inRowSpan hA ha₂
    have hb₁v := isValid_of_inRowSpan hB hb₁
    refine ⟨a₁.add a₂, b₁.add b₂, .add ha₁ ha₂, .add hb₁ hb₂, ?_⟩
    calc (a₁.add b₁).add (a₂.add b₂)
        = a₁.add (b₁.add (a₂.add b₂)) := ZassenhausRow.add_assoc _ _ _
      _ = a₁.add ((b₁.add a₂).add b₂) := by rw [← ZassenhausRow.add_assoc b₁ a₂ b₂]
      _ = a₁.add ((a₂.add b₁).add b₂) := by
          rw [ZassenhausRow.add_comm_of_isValid hb₁v ha₂v]
      _ = a₁.add (a₂.add (b₁.add b₂)) := by rw [ZassenhausRow.add_assoc a₂ b₁ b₂]
      _ = (a₁.add a₂).add (b₁.add b₂) := (ZassenhausRow.add_assoc _ _ _).symm

/-- Linear combination of `L` with `ZMod 2` coefficients `c`. -/
private def combineRows {n : ℕ} (L : List (ZassenhausRow n)) (c : Fin L.length → ZMod 2) :
    ZassenhausRow n :=
  (List.finRange L.length).foldr
    (fun i acc ↦ if c i = 1 then (L.get i).add acc else acc) (ZassenhausRow.zero n)

private lemma combineRows_left {n : ℕ} (L : List (ZassenhausRow n)) (c : Fin L.length → ZMod 2) :
    (combineRows L c).left = ∑ i : Fin L.length, c i • (L.get i).left := by
  unfold combineRows
  have hgen : ∀ l : List (Fin L.length),
      (l.foldr (fun i acc ↦ if c i = 1 then (L.get i).add acc else acc)
        (ZassenhausRow.zero n)).left =
      (l.map fun i ↦ c i • (L.get i).left).sum := by
    intro l
    induction l with
    | nil => simp
    | cons i t ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      split_ifs with h1
      · rw [ZassenhausRow.left_add, ih, h1, one_smul]
      · have h0 : c i = 0 := by
          by_contra hne; exact h1 (zmod2_eq_one_of_ne_zero hne)
        rw [ih, h0, zero_smul, zero_add]
  rw [hgen]
  change (List.map (fun i ↦ c i • (L.get i).left) (List.finRange L.length)).sum = _
  rw [← Multiset.sum_coe, ← Multiset.map_coe]
  rfl

private lemma combineRows_add_of_isValid {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)}
    {L : List (ZassenhausRow n)} (hL : ∀ r ∈ L, r.IsValid G₀ G₁)
    (c₁ c₂ : Fin L.length → ZMod 2) :
    (combineRows L c₁).add (combineRows L c₂) = combineRows L (c₁ + c₂) := by
  unfold combineRows
  let f : List (Fin L.length) → (Fin L.length → ZMod 2) → ZassenhausRow n :=
    fun l c ↦ l.foldr (fun i acc ↦ if c i = 1 then (L.get i).add acc else acc)
      (ZassenhausRow.zero n)
  have hgen : ∀ l : List (Fin L.length),
      (f l c₁).IsValid G₀ G₁ ∧ (f l c₂).IsValid G₀ G₁ ∧ (f l c₁).add (f l c₂) = f l (c₁ + c₂) := by
    intro l
    induction l with
    | nil =>
      exact ⟨ZassenhausRow.isValid_zero G₀ G₁, ZassenhausRow.isValid_zero G₀ G₁, by simp [f]⟩
    | cons i t ih =>
      obtain ⟨hv₁, hv₂, hadd⟩ := ih
      have hi_v : (L.get i).IsValid G₀ G₁ := hL _ (List.get_mem L i)
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases zmod2_cases' (c₁ i) with h1 | h1 <;> rcases zmod2_cases' (c₂ i) with h2 | h2
      · simp only [f, List.foldr_cons, Pi.add_apply, h1, h2, add_zero, h01, ↓reduceIte]
        exact ⟨hv₁, hv₂, hadd⟩
      · simp only [f, List.foldr_cons, Pi.add_apply, h1, h2, zero_add, h01, ↓reduceIte]
        refine ⟨hv₁, ZassenhausRow.isValid_add hi_v hv₂, ?_⟩
        rw [← ZassenhausRow.add_assoc, ZassenhausRow.add_comm_of_isValid hv₁ hi_v,
          ZassenhausRow.add_assoc]
        exact congrArg ((L.get i).add ·) hadd
      · simp only [f, List.foldr_cons, Pi.add_apply, h1, h2, add_zero, h01, ↓reduceIte]
        refine ⟨ZassenhausRow.isValid_add hi_v hv₁, hv₂, ?_⟩
        rw [ZassenhausRow.add_assoc]
        exact congrArg ((L.get i).add ·) hadd
      · simp only [f, List.foldr_cons, Pi.add_apply, h1, h2, h11, h01, ↓reduceIte]
        refine ⟨ZassenhausRow.isValid_add hi_v hv₁, ZassenhausRow.isValid_add hi_v hv₂, ?_⟩
        calc ((L.get i).add (f t c₁)).add ((L.get i).add (f t c₂))
            = (L.get i).add ((f t c₁).add ((L.get i).add (f t c₂))) :=
              ZassenhausRow.add_assoc _ _ _
          _ = (L.get i).add (((f t c₁).add (L.get i)).add (f t c₂)) := by
              rw [← ZassenhausRow.add_assoc (f t c₁) (L.get i) (f t c₂)]
          _ = (L.get i).add (((L.get i).add (f t c₁)).add (f t c₂)) := by
              rw [ZassenhausRow.add_comm_of_isValid hv₁ hi_v]
          _ = ((L.get i).add (L.get i)).add ((f t c₁).add (f t c₂)) := by
              rw [ZassenhausRow.add_assoc, ← ZassenhausRow.add_assoc]
          _ = (f t c₁).add (f t c₂) := by
              rw [ZassenhausRow.add_self_of_isValid hi_v, ZassenhausRow.zero_add]
          _ = f t (c₁ + c₂) := hadd
  exact (hgen (List.finRange L.length)).2.2

private lemma combineRows_zero {n : ℕ} (L : List (ZassenhausRow n)) :
    combineRows L 0 = ZassenhausRow.zero n := by
  unfold combineRows
  have hgen : ∀ l : List (Fin L.length),
      l.foldr (fun i acc ↦ if (0 : Fin L.length → ZMod 2) i = 1 then (L.get i).add acc else acc)
        (ZassenhausRow.zero n) = ZassenhausRow.zero n := by
    intro l
    induction l with
    | nil => rfl
    | cons i t ih =>
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      rw [List.foldr_cons]
      simp only [Pi.zero_apply, h01, ↓reduceIte]
      exact ih
  exact hgen _

private lemma combineRows_single {n : ℕ} (L : List (ZassenhausRow n)) (i₀ : Fin L.length) :
    combineRows L (Pi.single i₀ (1 : ZMod 2)) = L.get i₀ := by
  unfold combineRows
  have hgen : ∀ l : List (Fin L.length), l.Nodup →
      l.foldr (fun i acc ↦
          if (Pi.single (M := fun _ ↦ ZMod 2) i₀ 1) i = 1 then (L.get i).add acc else acc)
        (ZassenhausRow.zero n) =
      if i₀ ∈ l then L.get i₀ else ZassenhausRow.zero n := by
    intro l hnd
    induction l with
    | nil => simp
    | cons i t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.foldr_cons, ih hnd.2]
      by_cases hi : i = i₀
      · subst hi
        simp [hnd.1]
      · have hne : (Pi.single (M := fun _ ↦ ZMod 2) i₀ 1) i ≠ 1 := by
          rw [Pi.single_eq_of_ne hi]; decide
        simp [Ne.symm hi]
  rw [hgen (List.finRange L.length) (List.nodup_finRange L.length)]
  simp

private lemma exists_combineRows_of_inRowSpan {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)}
    {L : List (ZassenhausRow n)} (hL : ∀ r ∈ L, r.IsValid G₀ G₁) {r : ZassenhausRow n}
    (hr : InRowSpan L r) : ∃ c : Fin L.length → ZMod 2, combineRows L c = r := by
  induction hr with
  | zero => exact ⟨0, combineRows_zero L⟩
  | mem hx =>
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨Pi.single ⟨i, hi⟩ 1, by simpa using combineRows_single L ⟨i, hi⟩⟩
  | add _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨c₁, rfl⟩
    rcases ih₂ with ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, (combineRows_add_of_isValid hL c₁ c₂).symm⟩

/-- **Property (i), part 2 (`main.tex` lines 575–577)**: the nonzero left registers of
`zassenhausElim (initZassenhaus S₀ S₁)` span the binary vector space
$\langle \mathsf{revbin}(g \cdot h) \mid g \in G_0, h \in G_1\rangle$. -/
theorem zassenhausElim_left_span {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)}
    {S₀ S₁ : List (PauliOp (Fin n))}
    (hgen₀ : Subgroup.closure {g | g ∈ S₀} = G₀.stabilizer)
    (hgen₁ : Subgroup.closure {h | h ∈ S₁} = G₁.stabilizer) :
    let pivs := (zassenhausElim (initZassenhaus S₀ S₁)).1
    Submodule.span (ZMod 2) (Set.range fun i : Fin pivs.length ↦ (pivs.get i).2.left) =
      Submodule.span (ZMod 2)
        {v : Fin (2 * n) → ZMod 2 | ∃ g ∈ G₀.stabilizer, ∃ h ∈ G₁.stabilizer,
          v = (PauliWord.ofPauliOp (g * h)).revbinZMod} := by
  dsimp only
  have hS₀ : ∀ g ∈ S₀, g ∈ G₀.stabilizer := fun g hg ↦ hgen₀ ▸ Subgroup.subset_closure hg
  have hS₁ : ∀ h ∈ S₁, h ∈ G₁.stabilizer := fun h hh ↦ hgen₁ ▸ Subgroup.subset_closure hh
  have hinit_v := isValid_initZassenhaus hS₀ hS₁
  set res := zassenhausElim (initZassenhaus S₀ S₁)
  have hall_v := zassenhausElim_valid hinit_v
  have hA_v : ∀ r ∈ res.1.map Prod.snd, r.IsValid G₀ G₁ :=
    fun r hr ↦ hall_v r (List.mem_append_left _ hr)
  have hB_v : ∀ r ∈ res.2, r.IsValid G₀ G₁ :=
    fun r hr ↦ hall_v r (List.mem_append_right _ hr)
  have hzero := zassenhausElim_zeros_left hinit_v
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hv := hA_v (res.1.get i).2 (List.mem_map.mpr ⟨res.1.get i, List.get_mem _ i, rfl⟩)
    exact Submodule.subset_span ⟨(res.1.get i).2.mid, hv.1, (res.1.get i).2.right, hv.2.1, hv.2.2⟩
  · rw [Submodule.span_le]
    rintro v ⟨g, hg, h, hh, rfl⟩
    let r : ZassenhausRow n := ⟨(PauliWord.ofPauliOp (g * h)).revbinZMod, g, h⟩
    have hr_span : InRowSpan (zassenhausMatrixRows (initZassenhaus S₀ S₁)) r :=
      (zassenhausElim_span_eq hinit_v r).mpr
        ((inRowSpan_initZassenhaus_iff hgen₀ hgen₁).mpr ⟨hg, hh, rfl⟩)
    obtain ⟨a, b, ha, hb, heq⟩ := inRowSpan_append_split hA_v hB_v hr_span
    have hb_left : b.left = 0 := left_eq_zero_of_inRowSpan hzero hb
    obtain ⟨c, hc⟩ := exists_combineRows_of_inRowSpan hA_v ha
    have hv_eq : r.left = ∑ i : Fin (res.1.map Prod.snd).length,
        c i • ((res.1.map Prod.snd).get i).left := by
      rw [heq, ZassenhausRow.left_add, hb_left, add_zero, ← hc, combineRows_left]
    change r.left ∈ _
    rw [hv_eq]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hlen : (res.1.map Prod.snd).length = res.1.length := List.length_map _
    refine ⟨i.cast hlen, ?_⟩
    simp

/-- **Zassenhaus kernel / intersection property (`main.tex` line 674)**:
Every pair `(g, h) ∈ G₀ × G₁` with the same Pauli word (`word g = word h`) belongs to the row span
of the zero-left rows `(zassenhausElim (initZassenhaus S₀ S₁)).2`. In particular, the middle
registers of those zero-left rows generate `{g ∈ G₀ | ∃ γ ∈ {1, -1}, γ g ∈ G₁}`. -/
theorem zassenhausElim_zeros_generate_inter {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)}
    {S₀ S₁ : List (PauliOp (Fin n))}
    (hgen₀ : Subgroup.closure {g | g ∈ S₀} = G₀.stabilizer)
    (hgen₁ : Subgroup.closure {h | h ∈ S₁} = G₁.stabilizer)
    {g h : PauliOp (Fin n)} (hg : g ∈ G₀.stabilizer) (hh : h ∈ G₁.stabilizer)
    (hword : PauliWord.ofPauliOp g = PauliWord.ofPauliOp h) :
    InRowSpan (zassenhausElim (initZassenhaus S₀ S₁)).2 ⟨0, g, h⟩ := by
  have hS₀ : ∀ x ∈ S₀, x ∈ G₀.stabilizer := fun x hx ↦ hgen₀ ▸ Subgroup.subset_closure hx
  have hS₁ : ∀ x ∈ S₁, x ∈ G₁.stabilizer := fun x hx ↦ hgen₁ ▸ Subgroup.subset_closure hx
  have hinit_v := isValid_initZassenhaus hS₀ hS₁
  set res := zassenhausElim (initZassenhaus S₀ S₁)
  have hall_v := zassenhausElim_valid hinit_v
  have hA_v : ∀ r ∈ res.1.map Prod.snd, r.IsValid G₀ G₁ :=
    fun r hr ↦ hall_v r (List.mem_append_left _ hr)
  have hB_v : ∀ r ∈ res.2, r.IsValid G₀ G₁ :=
    fun r hr ↦ hall_v r (List.mem_append_right _ hr)
  have hzero := zassenhausElim_zeros_left hinit_v
  have hr_v : (⟨0, g, h⟩ : ZassenhausRow n).IsValid G₀ G₁ := by
    refine ⟨hg, hh, ?_⟩
    simp [PauliWord.ofPauliOp_mul, hword]
  have hr_span : InRowSpan (zassenhausMatrixRows (initZassenhaus S₀ S₁)) ⟨0, g, h⟩ :=
    (zassenhausElim_span_eq hinit_v _).mpr ((inRowSpan_initZassenhaus_iff hgen₀ hgen₁).mpr hr_v)
  obtain ⟨a, b, ha, hb, heq⟩ := inRowSpan_append_split hA_v hB_v hr_span
  have hb_left : b.left = 0 := left_eq_zero_of_inRowSpan hzero hb
  obtain ⟨c, hc⟩ := exists_combineRows_of_inRowSpan hA_v ha
  have ha_left : a.left = 0 := by
    have h0 := congrArg ZassenhausRow.left heq
    simpa [hb_left] using h0.symm
  have hc0 : c = 0 := by
    have hlin := zassenhausElim_left_linearIndependent hinit_v
    have hlen : (res.1.map Prod.snd).length = res.1.length := List.length_map _
    have hsum0 : (∑ i : Fin res.1.length, c (i.cast hlen.symm) • (res.1.get i).2.left) = 0 := by
      have h1 : (combineRows (res.1.map Prod.snd) c).left = 0 := by rw [hc, ha_left]
      rw [combineRows_left] at h1
      rw [← h1]
      refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun j ↦ ?_
      simp
    have hzero_c := (Fintype.linearIndependent_iff.mp hlin) (fun i ↦ c (i.cast hlen.symm)) hsum0
    ext i
    simpa using hzero_c (i.cast hlen)
  have ha_zero : a = ZassenhausRow.zero n := by
    rw [← hc, hc0, combineRows_zero]
  rw [heq, ha_zero, ZassenhausRow.zero_add]
  exact hb

/-- For every zero-left row `r` of `zassenhausElim`, its middle and right registers agree up to
sign: `r.right = r.mid ∨ r.right = PauliOp.negOne * r.mid` (`main.tex` line 674). -/
theorem zassenhausElim_zero_row_sign {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)}
    {rows : List (ZassenhausRow n)} (hvalid : ∀ r ∈ rows, r.IsValid G₀ G₁)
    {r : ZassenhausRow n} (hr : r ∈ (zassenhausElim rows).2) :
    r.mid ∈ G₀.stabilizer ∧ r.right ∈ G₁.stabilizer ∧
      (r.right = r.mid ∨ r.right = PauliOp.negOne * r.mid) := by
  have hv : r.IsValid G₀ G₁ := zassenhausElim_valid hvalid r (List.mem_append_right _ hr)
  have h0 : r.left = 0 := zassenhausElim_zeros_left hvalid r hr
  have hword : PauliWord.ofPauliOp r.mid = PauliWord.ofPauliOp r.right := by
    have hrev :
        (PauliWord.ofPauliOp (r.mid * r.right)).revbinZMod = (0 : PauliWord n).revbinZMod := by
      rw [← hv.2.2, h0, PauliWord.revbinZMod_zero]
    have hsum0 := PauliWord.revbinZMod_injective n hrev
    rw [PauliWord.ofPauliOp_mul] at hsum0
    calc PauliWord.ofPauliOp r.mid
        = PauliWord.ofPauliOp r.mid + PauliWord.ofPauliOp r.right +
            PauliWord.ofPauliOp r.right := by
          rw [add_assoc, PauliWord.add_self, add_zero]
      _ = PauliWord.ofPauliOp r.right := by rw [hsum0, zero_add]
  have hm_sign : PauliWord.localPhase r.mid = 0 ∨ PauliWord.localPhase r.mid = 2 :=
    (PauliWord.isSignedWord_iff _).mp
      ((PauliWord.isSignedWord_iff_mul_self_eq_one _).mpr (G₀.mul_self_eq_one hv.1))
  have hr_sign : PauliWord.localPhase r.right = 0 ∨ PauliWord.localPhase r.right = 2 :=
    (PauliWord.isSignedWord_iff _).mp
      ((PauliWord.isSignedWord_iff_mul_self_eq_one _).mpr (G₁.mul_self_eq_one hv.2.1))
  refine ⟨hv.1, hv.2.1, ?_⟩
  have hm_eq := PauliWord.eq_phase_mul_word r.mid
  have hr_eq := PauliWord.eq_phase_mul_word r.right
  rw [← hword] at hr_eq
  rcases hm_sign with h1 | h1 <;> rcases hr_sign with h2 | h2
  · left; rw [hm_eq, hr_eq, h1, h2]
  · right
    rw [hm_eq, hr_eq, h1, h2, ← PauliOp.negOne_def]
    have h01 : (PauliOp.mk (ι := Fin n) 0 0 0) = 1 := by ext <;> simp
    rw [h01, one_mul]
  · right
    rw [hm_eq, hr_eq, h1, h2, ← PauliOp.negOne_def, ← mul_assoc]
    have hnn : (PauliOp.negOne (ι := Fin n)) * PauliOp.negOne = 1 := by
      ext q
      · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne, Pi.zero_apply,
          zero_mul, sum_const_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero,
          PauliOp.phase_one]
        decide
      · simp
      · simp
    have h01 : (PauliOp.mk (ι := Fin n) 0 0 0) = 1 := by ext <;> simp
    rw [hnn, h01]
  · left; rw [hm_eq, hr_eq, h1, h2]

/-! ### 6. Downward minimal-vector reduction (`minimizeWithPivots`, `main.tex:585–589`) -/

/-- Downward minimal-vector reduction (`main.tex` lines 586–588): starting from the appended row
`⟨B.revbinZMod, 1, 1⟩`, sweep through pivot rows `(c, r)` in increasing column order and add `r`
whenever the current left register has a `1` in column `c`. -/
def minimizeWithPivots {n : ℕ} (pivots : List (Fin (2 * n) × ZassenhausRow n))
    (B : PauliWord n) : ZassenhausRow n :=
  pivots.foldl (fun b pr ↦ if b.left pr.1 = 1 then b.add pr.2 else b) ⟨B.revbinZMod, 1, 1⟩

/-- Full two-child minimal-word algorithm (`main.tex` lines 568–589) solving Eq. (3). -/
def zassenhausMinimize {n : ℕ} (S₀ S₁ : List (PauliOp (Fin n))) (B : PauliWord n) :
    ZassenhausRow n :=
  minimizeWithPivots (zassenhausElim (initZassenhaus S₀ S₁)).1 B

/-- Single-child minimal-word algorithm (`main.tex` lines 628–632) solving Eq. (3) in
$O(n \cdot \lvert S_0\rvert) \le O(n^2)$ time given an REF stabilizer generating list `S₀`. -/
def singleChildMinimize {n : ℕ} (S₀ : List (Fin (2 * n) × PauliOp (Fin n))) (B : PauliWord n) :
    ZassenhausRow n :=
  minimizeWithPivots (S₀.map fun p ↦ (p.1, ⟨(PauliWord.ofPauliOp p.2).revbinZMod, 1, p.2⟩)) B

private lemma minimizeWithPivots_inv {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)}
    (pivots : List (Fin (2 * n) × ZassenhausRow n)) (B : PauliWord n)
    (hstrict : (pivots.map Prod.fst).Pairwise (· < ·))
    (hlead : ∀ p ∈ pivots, IsLeadingCol p.2.left p.1)
    (hvalid : ∀ p ∈ pivots, p.2.IsValid G₀ G₁) :
    let res := minimizeWithPivots pivots B
    res.mid ∈ G₀.stabilizer ∧ res.right ∈ G₁.stabilizer ∧
      res.left = (PauliWord.ofPauliOp (res.mid * B.toPauliOp * res.right)).revbinZMod ∧
      ∀ p ∈ pivots, res.left p.1 = 0 := by
  have hgen : ∀ (l : List (Fin (2 * n) × ZassenhausRow n)) (b : ZassenhausRow n),
      (l.map Prod.fst).Pairwise (· < ·) →
      (∀ p ∈ l, IsLeadingCol p.2.left p.1) →
      (∀ p ∈ l, p.2.IsValid G₀ G₁) →
      b.mid ∈ G₀.stabilizer → b.right ∈ G₁.stabilizer →
      b.left = (PauliWord.ofPauliOp (b.mid * B.toPauliOp * b.right)).revbinZMod →
      let res := l.foldl (fun acc pr ↦ if acc.left pr.1 = 1 then acc.add pr.2 else acc) b
      res.mid ∈ G₀.stabilizer ∧ res.right ∈ G₁.stabilizer ∧
        res.left = (PauliWord.ofPauliOp (res.mid * B.toPauliOp * res.right)).revbinZMod ∧
        (∀ p ∈ l, res.left p.1 = 0) ∧
        (∀ j : Fin (2 * n), (∀ p ∈ l, j < p.1) → res.left j = b.left j) := by
    intro l
    induction l with
    | nil =>
      intro b _ _ _ hm hr hl
      exact ⟨hm, hr, hl, (fun _ h ↦ by cases h), (fun _ _ ↦ rfl)⟩
    | cons a t ih =>
      intro b hst hld hvd hm hr hl
      simp only [List.map_cons, List.pairwise_cons] at hst
      have ha_ld := hld a List.mem_cons_self
      have ha_vd := hvd a List.mem_cons_self
      set b' := if b.left a.1 = 1 then b.add a.2 else b
      have hb'_m : b'.mid ∈ G₀.stabilizer := by
        dsimp only [b']; split_ifs
        · exact G₀.stabilizer.mul_mem ha_vd.1 hm
        · exact hm
      have hb'_r : b'.right ∈ G₁.stabilizer := by
        dsimp only [b']; split_ifs
        · exact G₁.stabilizer.mul_mem hr ha_vd.2.1
        · exact hr
      have hb'_l : b'.left =
          (PauliWord.ofPauliOp (b'.mid * B.toPauliOp * b'.right)).revbinZMod := by
        dsimp only [b']; split_ifs
        · rw [ZassenhausRow.left_add, ZassenhausRow.mid_add, ZassenhausRow.right_add, hl,
            ha_vd.2.2]
          simp only [PauliWord.ofPauliOp_mul, PauliWord.revbinZMod_add]
          abel
        · exact hl
      have hb'_a0 : b'.left a.1 = 0 := by
        dsimp only [b']; split_ifs with h1
        · simp [h1, ha_ld.1, zmod2_add_self']
        · by_contra hne; exact h1 (zmod2_eq_one_of_ne_zero hne)
      have hb'_lt : ∀ j : Fin (2 * n), j < a.1 → b'.left j = b.left j := by
        intro j hj
        dsimp only [b']; split_ifs
        · simp [ha_ld.2 j hj]
        · rfl
      obtain ⟨rm, rr, rl, rp, rlt⟩ :=
        ih b' hst.2 (fun p hp ↦ hld p (List.mem_cons_of_mem _ hp))
          (fun p hp ↦ hvd p (List.mem_cons_of_mem _ hp)) hb'_m hb'_r hb'_l
      dsimp only [List.foldl_cons]
      refine ⟨rm, rr, rl, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hpt
        · rw [rlt p.1 (fun q hq ↦ hst.1 q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)), hb'_a0]
        · exact rp p hpt
      · intro j hj
        have hja : j < a.1 := hj a List.mem_cons_self
        have hjt : ∀ p ∈ t, j < p.1 := fun p hp ↦ hj p (List.mem_cons_of_mem _ hp)
        rw [rlt j hjt, hb'_lt j hja]
  have h := hgen pivots ⟨B.revbinZMod, 1, 1⟩ hstrict hlead hvalid
    G₀.stabilizer.one_mem G₁.stabilizer.one_mem (by simp)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Core lexicographic optimality of `minimizeWithPivots`: if the pivot left registers span
`{revbin(g * h) | g ∈ G₀, h ∈ G₁}`, then `minimizeWithPivots pivots B` achieves the exact
lexicographic minimum of `revbin (word (g * B * h))` over `g ∈ G₀, h ∈ G₁`. -/
theorem minimizeWithPivots_minimal {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)}
    (pivots : List (Fin (2 * n) × ZassenhausRow n)) (B : PauliWord n)
    (hstrict : (pivots.map Prod.fst).Pairwise (· < ·))
    (hlead : ∀ p ∈ pivots, IsLeadingCol p.2.left p.1)
    (hvalid : ∀ p ∈ pivots, p.2.IsValid G₀ G₁)
    (hspan : ∀ g ∈ G₀.stabilizer, ∀ h ∈ G₁.stabilizer,
      (PauliWord.ofPauliOp (g * h)).revbinZMod ∈
        Submodule.span (ZMod 2) (Set.range fun i : Fin pivots.length ↦ (pivots.get i).2.left)) :
    let res := minimizeWithPivots pivots B
    res.mid ∈ G₀.stabilizer ∧ res.right ∈ G₁.stabilizer ∧
      ∀ g ∈ G₀.stabilizer, ∀ h ∈ G₁.stabilizer,
        toLex (PauliWord.ofPauliOp (res.mid * B.toPauliOp * res.right)).revbin ≤
          toLex (PauliWord.ofPauliOp (g * B.toPauliOp * h)).revbin := by
  dsimp only
  obtain ⟨hm, hr, hl, hpiv0⟩ := minimizeWithPivots_inv pivots B hstrict hlead hvalid
  set res := minimizeWithPivots pivots B
  refine ⟨hm, hr, ?_⟩
  intro g hg h hh
  set u := (PauliWord.ofPauliOp (res.mid * B.toPauliOp * res.right)).revbinZMod
  set w := (PauliWord.ofPauliOp (g * B.toPauliOp * h)).revbinZMod
  by_cases huw : u = w
  · have hrb : (PauliWord.ofPauliOp (res.mid * B.toPauliOp * res.right)).revbin =
        (PauliWord.ofPauliOp (g * B.toPauliOp * h)).revbin := by
      ext j
      rw [PauliWord.revbin_apply, PauliWord.revbin_apply]
      exact congrArg zmod2ToBool (congrFun huw j)
    rw [hrb]
  · have hdiff_mem : u + w ∈ Submodule.span (ZMod 2)
        (Set.range fun i : Fin pivots.length ↦ (pivots.get i).2.left) := by
      have heq : u + w = (PauliWord.ofPauliOp ((res.mid * g) * (res.right * h))).revbinZMod := by
        simp only [u, w, PauliWord.ofPauliOp_mul, PauliWord.ofPauliOp_toPauliOp,
          PauliWord.revbinZMod_add]
        ext j
        have hj : B.revbinZMod j + B.revbinZMod j = 0 := zmod2_add_self' (B.revbinZMod j)
        simp only [Pi.add_apply]
        linear_combination hj
      rw [heq]
      exact hspan (res.mid * g) (G₀.stabilizer.mul_mem hm hg)
        (res.right * h) (G₁.stabilizer.mul_mem hr hh)
    rw [Submodule.mem_span_range_iff_exists_fun] at hdiff_mem
    rcases hdiff_mem with ⟨c, hc⟩
    classical
    let s : Finset (Fin pivots.length) := Finset.univ.filter fun i ↦ c i ≠ 0
    have hs : s.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hc0 : ∀ i, c i = 0 := fun i ↦ by
        by_contra hne
        have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hempty] at hi; exact Finset.notMem_empty _ hi
      have h0 : u + w = 0 := by rw [← hc]; simp [hc0]
      apply huw
      calc u = u + w + w := by rw [add_assoc, vec_add_self, add_zero]
        _ = w := by rw [h0, zero_add]
    let i₀ := s.min' hs
    have hi₀_mem : i₀ ∈ s := Finset.min'_mem s hs
    have hci₀ : c i₀ = 1 := zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hi₀_mem).2
    let cstar : Fin (2 * n) := (pivots.get i₀).1
    have hlt_eq : ∀ j : Fin (2 * n), j < cstar → u j = w j := by
      intro j hj
      have hvj : (u + w) j = 0 := by
        rw [← hc]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hci : c i = 0
        · simp [hci]
        · have hi_mem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
          have hle : i₀ ≤ i := Finset.min'_le s i hi_mem
          have hcol_le : cstar ≤ (pivots.get i).1 := by
            rcases eq_or_lt_of_le hle with rfl | hlt'
            · exact le_refl _
            · have hpw := List.pairwise_iff_getElem.mp hstrict i₀.val i.val
                (by simp) (by simp) hlt'
              exact le_of_lt (by simpa [cstar] using hpw)
          have h0 : (pivots.get i).2.left j = 0 :=
            (hlead _ (List.get_mem pivots i)).2 j (lt_of_lt_of_le hj hcol_le)
          rw [h0, mul_zero]
      have hadd := congrArg (· + w j) hvj
      simpa [add_assoc, zmod2_add_self'] using hadd
    have hcstar_diff : (u + w) cstar = 1 := by
      rw [← hc]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i₀]
      · rw [hci₀, one_mul, (hlead _ (List.get_mem pivots i₀)).1]
      · intro i _ hne'
        by_cases hci : c i = 0
        · simp [hci]
        · have hi_mem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
          have hlt' : i₀ < i := lt_of_le_of_ne (Finset.min'_le s i hi_mem) hne'.symm
          have hcol_lt : cstar < (pivots.get i).1 := by
            have hpw := List.pairwise_iff_getElem.mp hstrict i₀.val i.val
              (by simp) (by simp) hlt'
            simpa [cstar] using hpw
          have h0 : (pivots.get i).2.left cstar = 0 :=
            (hlead _ (List.get_mem pivots i)).2 cstar hcol_lt
          rw [h0, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hu_cstar : u cstar = 0 := by
      rw [← hl]; exact hpiv0 (pivots.get i₀) (List.get_mem pivots i₀)
    have hw_cstar : w cstar = 1 := by
      simp only [Pi.add_apply, hu_cstar, zero_add] at hcstar_diff
      exact hcstar_diff
    apply le_of_lt
    refine ⟨cstar, ?_, ?_⟩
    · intro j hj
      change (PauliWord.ofPauliOp (res.mid * B.toPauliOp * res.right)).revbin j =
        (PauliWord.ofPauliOp (g * B.toPauliOp * h)).revbin j
      rw [PauliWord.revbin_apply, PauliWord.revbin_apply]
      exact congrArg zmod2ToBool (hlt_eq j hj)
    · change (PauliWord.ofPauliOp (res.mid * B.toPauliOp * res.right)).revbin cstar <
        (PauliWord.ofPauliOp (g * B.toPauliOp * h)).revbin cstar
      rw [PauliWord.revbin_apply, PauliWord.revbin_apply]
      change zmod2ToBool (u cstar) < zmod2ToBool (w cstar)
      rw [hu_cstar, hw_cstar, zmod2ToBool_zero, zmod2ToBool_one]
      decide

/-- **Main correctness theorem for Section 3.2 (`main.tex` lines 568–589)**:
`zassenhausMinimize S₀ S₁ B` computes `(k_min, g_min, h_min)` solving Eq. (3)
(`eq:minimal-objective`) whenever `S₀` generates `G₀` and `S₁` generates `G₁`. -/
theorem zassenhausMinimize_correct {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)}
    {S₀ S₁ : List (PauliOp (Fin n))} (B : PauliWord n)
    (hgen₀ : Subgroup.closure {g | g ∈ S₀} = G₀.stabilizer)
    (hgen₁ : Subgroup.closure {h | h ∈ S₁} = G₁.stabilizer) :
    let res := zassenhausMinimize S₀ S₁ B
    res.mid ∈ G₀.stabilizer ∧ res.right ∈ G₁.stabilizer ∧
      ∀ g ∈ G₀.stabilizer, ∀ h ∈ G₁.stabilizer,
        toLex (PauliWord.ofPauliOp (res.mid * B.toPauliOp * res.right)).revbin ≤
          toLex (PauliWord.ofPauliOp (g * B.toPauliOp * h)).revbin := by
  have hS₀ : ∀ x ∈ S₀, x ∈ G₀.stabilizer := fun x hx ↦ hgen₀ ▸ Subgroup.subset_closure hx
  have hS₁ : ∀ x ∈ S₁, x ∈ G₁.stabilizer := fun x hx ↦ hgen₁ ▸ Subgroup.subset_closure hx
  have hinit_v := isValid_initZassenhaus hS₀ hS₁
  apply minimizeWithPivots_minimal _ B (zassenhausElim_pivots_strict hinit_v)
    (zassenhausElim_pivots_lead hinit_v)
    (fun p hp ↦ zassenhausElim_valid hinit_v p.2
      (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
  intro g hg h hh
  rw [zassenhausElim_left_span hgen₀ hgen₁]
  exact Submodule.subset_span ⟨g, hg, h, hh, rfl⟩

/-- **Single-child optimality and complexity theorem (`main.tex` lines 628–632)**:
Given an REF generating list `S₀` for `G₀`, `singleChildMinimize S₀ B` finds `(1, h_min)` solving
Eq. (3) over `G₀ × G₀` in `S₀.length ≤ n` row operations (hence $O(n \cdot \lvert S_0\rvert) \le
O(n^2)$ bit operations). -/
theorem singleChildMinimize_correct {n : ℕ} {G₀ : StabilizerCode (Fin n)}
    (S₀ : List (Fin (2 * n) × PauliOp (Fin n))) (B : PauliWord n)
    (hstrict : (S₀.map Prod.fst).Pairwise (· < ·))
    (hlead : ∀ p ∈ S₀, IsLeadingCol (PauliWord.ofPauliOp p.2).revbinZMod p.1)
    (hgen₀ : Subgroup.closure {g | ∃ p ∈ S₀, p.2 = g} = G₀.stabilizer) :
    let res := singleChildMinimize S₀ B
    res.mid = 1 ∧ res.right ∈ G₀.stabilizer ∧
      S₀.length ≤ n ∧
      ∀ g ∈ G₀.stabilizer, ∀ h ∈ G₀.stabilizer,
        toLex (PauliWord.ofPauliOp (res.mid * B.toPauliOp * res.right)).revbin ≤
          toLex (PauliWord.ofPauliOp (g * B.toPauliOp * h)).revbin := by
  dsimp only
  have hS₀_mem : ∀ p ∈ S₀, p.2 ∈ G₀.stabilizer := fun p hp ↦
    hgen₀ ▸ Subgroup.subset_closure ⟨p, hp, rfl⟩
  let pivs := S₀.map fun p ↦ (p.1, (⟨(PauliWord.ofPauliOp p.2).revbinZMod, 1, p.2⟩ :
    ZassenhausRow n))
  have hp_strict : (pivs.map Prod.fst).Pairwise (· < ·) := by
    have heq : pivs.map Prod.fst = S₀.map Prod.fst := by simp [pivs]
    rw [heq]; exact hstrict
  have hp_lead : ∀ p ∈ pivs, IsLeadingCol p.2.left p.1 := by
    intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hlead q hq
  have hp_valid : ∀ p ∈ pivs, p.2.IsValid G₀ G₀ := by
    intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact ⟨G₀.stabilizer.one_mem, hS₀_mem q hq, by simp⟩
  have hmid_one : (singleChildMinimize S₀ B).mid = 1 := by
    have hgen : ∀ (l : List (Fin (2 * n) × ZassenhausRow n)) (b : ZassenhausRow n),
        (∀ p ∈ l, p.2.mid = 1) → b.mid = 1 →
        (l.foldl (fun acc pr ↦ if acc.left pr.1 = 1 then acc.add pr.2 else acc) b).mid = 1 := by
      intro l
      induction l with
      | nil => intro b _ hb; exact hb
      | cons a t ih =>
        intro b h1 hb
        apply ih _ (fun p hp ↦ h1 p (List.mem_cons_of_mem _ hp))
        dsimp only
        split_ifs
        · simp [h1 a List.mem_cons_self, hb]
        · exact hb
    exact hgen pivs ⟨B.revbinZMod, 1, 1⟩
      (fun p hp ↦ by rcases List.mem_map.mp hp with ⟨q, _, rfl⟩; rfl) rfl
  -- Rank bound: S₀.length ≤ finrank (symplecticSubspace) ≤ n
  have hlen_le_n : S₀.length ≤ n := by
    let revLin : (Fin n → ZMod 2 × ZMod 2) →ₗ[ZMod 2] (Fin (2 * n) → ZMod 2) :=
      { toFun := fun v ↦ (PauliWord.mk (fun q ↦ (v q).1) (fun q ↦ (v q).2)).revbinZMod
        map_add' := fun u v ↦ by
          have hadd : PauliWord.mk (fun q ↦ (u q + v q).1) (fun q ↦ (u q + v q).2) =
              PauliWord.mk (fun q ↦ (u q).1) (fun q ↦ (u q).2) +
                PauliWord.mk (fun q ↦ (v q).1) (fun q ↦ (v q).2) := by
            ext q <;> rfl
          simpa using congrArg PauliWord.revbinZMod hadd
        map_smul' := fun c u ↦ PauliWord.revbinZMod_smul c
          (PauliWord.mk (fun q ↦ (u q).1) (fun q ↦ (u q).2)) }
    have hrev_li : LinearIndependent (ZMod 2)
        fun i : Fin S₀.length ↦ (PauliWord.ofPauliOp (S₀.get i).2).revbinZMod := by
      rw [Fintype.linearIndependent_iff]
      intro c hsum i
      by_contra hci
      let l : List (Fin (2 * n) × (Fin (2 * n) → ZMod 2)) :=
        S₀.map fun p ↦ (p.1, (PauliWord.ofPauliOp p.2).revbinZMod)
      have hlen : l.length = S₀.length := List.length_map _
      have hl_strict : (l.map Prod.fst).Pairwise (· < ·) := by
        have heq : l.map Prod.fst = S₀.map Prod.fst := by simp [l]
        rw [heq]; exact hstrict
      have hne0 := left_sum_ne_zero_of_strict hl_strict
        (fun p hp ↦ by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hlead q hq)
        (c := fun j ↦ c (j.cast hlen)) ⟨i.cast hlen.symm, by simpa using hci⟩
      apply hne0
      rw [← hsum]
      refine Fintype.sum_equiv (finCongr hlen) _ _ fun j ↦ ?_
      simp [l]
    have hsymp_li : LinearIndependent (ZMod 2)
        fun i : Fin S₀.length ↦
          (⟨(S₀.get i).2.symplecticVec,
            StabilizerCode.mem_symplecticSubspace_iff.mpr
              ⟨(S₀.get i).2, hS₀_mem _ (List.get_mem S₀ i), rfl⟩⟩ :
            G₀.symplecticSubspace) := by
      refine LinearIndependent.of_comp (revLin.comp G₀.symplecticSubspace.subtype) ?_
      convert hrev_li using 1
      ext i j
      have hword : PauliWord.mk (fun q ↦ ((S₀.get i).2.symplecticVec q).1)
          (fun q ↦ ((S₀.get i).2.symplecticVec q).2) = PauliWord.ofPauliOp (S₀.get i).2 := by
        ext q <;> simp
      exact congrFun (congrArg PauliWord.revbinZMod hword) j
    have hcard_le : S₀.length ≤ Module.finrank (ZMod 2) G₀.symplecticSubspace := by
      have h := hsymp_li.fintype_card_le_finrank
      simpa using h
    have hrk := G₀.finrank_symplecticSubspace_le_card
    simp only [Fintype.card_fin] at hrk
    exact le_trans hcard_le hrk
  have hspan : ∀ g ∈ G₀.stabilizer, ∀ h ∈ G₀.stabilizer,
      (PauliWord.ofPauliOp (g * h)).revbinZMod ∈
        Submodule.span (ZMod 2) (Set.range fun i : Fin pivs.length ↦ (pivs.get i).2.left) := by
    intro g hg h hh
    have hgh : g * h ∈ Subgroup.closure {x | ∃ p ∈ S₀, p.2 = x} :=
      hgen₀.symm ▸ G₀.stabilizer.mul_mem hg hh
    refine Subgroup.closure_induction (p := fun x _ ↦
      (PauliWord.ofPauliOp x).revbinZMod ∈
        Submodule.span (ZMod 2) (Set.range fun i : Fin pivs.length ↦ (pivs.get i).2.left))
      ?_ ?_ ?_ ?_ hgh
    · rintro x ⟨p, hp, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      refine Submodule.subset_span ⟨⟨i, by simpa [pivs] using hi⟩, ?_⟩
      simp [pivs]
    · simp
    · intro x y _ _ ihx ihy
      rw [PauliWord.ofPauliOp_mul, PauliWord.revbinZMod_add]
      exact Submodule.add_mem _ ihx ihy
    · intro x _ ih; simpa using ih
  obtain ⟨_, hr_mem, hmin⟩ :=
    minimizeWithPivots_minimal pivs B hp_strict hp_lead hp_valid hspan
  exact ⟨hmid_one, hr_mem, hlen_le_n, hmin⟩

end Papers.arxiv_2606_24789
