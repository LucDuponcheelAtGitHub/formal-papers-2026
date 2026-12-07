module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Chandelkar, Samrath Singh Chadha,
   "Quadratic bounds for uncompletable words and matrix mortality", arXiv:2609.30817 (v2),
   https://arxiv.org/abs/2609.30817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30817.FlowerAutomaton

/-!
# Finite Renewal on the Literal Flower Automaton (`arXiv:2609.30817v2`)

Finite path-counting renewal identities on the literal flower automaton with arbitrary terminal
and initial weights. Every walk of length `n ≥ 2 * k - 1` reaches the central root within at most
`k - 1` steps and completes its first subsequent petal, yielding the matrix power identity
`adjacency C ^ n = ∑ c ∈ C, adjacency C ^ (n - c.length)` (`adjacency_renewal`) and its weighted
form (`weighted_adjacency_renewal`, `weighted_adjacency_renewal_at_bound`) without assuming unique
decipherability.

## Main declarations

* `Papers.arxiv_2609_30817.FlowerAutomaton.walks`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.walks_def`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.walks_zero`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.walks_succ_none`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.walks_succ_some`
* `Papers.arxiv_2609_30817.FlowerAutomaton.rootDelay`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.rootDelay_def`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.rootDelay_root`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.rootDelay_internal_pos`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.rootDelay_next`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.rootDelay_enter`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.rootDelay_lt`
* `Papers.arxiv_2609_30817.FlowerAutomaton.walks_to_root`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.walks_root_renewal`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.walks_renewal`
* `Papers.arxiv_2609_30817.FlowerAutomaton.adjacency`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.adjacency_def`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.adjacency_apply`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.adjacency_mulVec`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.walks_eq_mulVec_power`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.adjacency_renewal`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.weighted_adjacency_renewal`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.weighted_adjacency_renewal_at_bound`

## Source correspondence

* `code-bounds-proof.tex` (,
  `\eqref{eq:deletion}`, and `\eqref{eq:finite-recurrence}`).
* `anc/proof/Proof/FlowerRenewal.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace FlowerAutomaton

open scoped BigOperators

section UnlabelledWalks

variable {α : Type*}

/-- Number of unlabelled edge walks of length `n` in the literal flower graph starting at `s` and
weighted at the terminal state by `y`. Parallel root edges remain distinct. -/
def walks (C : Finset (List α)) (y : State C → ℕ) : ℕ → State C → ℕ
  | 0, s => y s
  | n + 1, none => ∑ c : Codeword C, walks C y n (after C c 0)
  | n + 1, some ⟨c, j⟩ => walks C y n (after C c (j.val + 1))

/-- Definitional unfolding of `walks`. -/
theorem walks_def (C : Finset (List α)) (y : State C → ℕ) (n : ℕ) (s : State C) :
    walks C y n s =
      match n, s with
      | 0, s => y s
      | n' + 1, none => ∑ c : Codeword C, walks C y n' (after C c 0)
      | n' + 1, some ⟨c, j⟩ => walks C y n' (after C c (j.val + 1)) := by
  cases n <;> cases s <;> rfl

/-- Zero-length walks evaluate the terminal weight directly. -/
@[simp] theorem walks_zero (C : Finset (List α)) (y : State C → ℕ) (s : State C) :
    walks C y 0 s = y s := rfl

/-- Stepping from the central root `none` sums over all petals in `C`. -/
theorem walks_succ_none (C : Finset (List α)) (y : State C → ℕ) (n : ℕ) :
    walks C y (n + 1) none = ∑ c : Codeword C, walks C y n (after C c 0) := rfl

/-- Stepping from an internal state `some ⟨c, j⟩` advances deterministically along petal `c`. -/
@[simp] theorem walks_succ_some (C : Finset (List α)) (y : State C → ℕ) (n : ℕ)
    (c : Codeword C) (j : Fin (c.val.length - 1)) :
    walks C y (n + 1) (some ⟨c, j⟩) = walks C y n (after C c (j.val + 1)) := rfl

/-- Number of remaining internal steps from state `s` to the central root `none`. -/
def rootDelay (C : Finset (List α)) (s : State C) : ℕ :=
  (remainder C s).length

/-- Definitional unfolding of `rootDelay`. -/
theorem rootDelay_def (C : Finset (List α)) (s : State C) :
    rootDelay C s = (remainder C s).length := rfl

/-- The central root has zero `rootDelay`. -/
@[simp] theorem rootDelay_root (C : Finset (List α)) : rootDelay C none = 0 := rfl

/-- Every internal state has positive `rootDelay`. -/
theorem rootDelay_internal_pos (C : Finset (List α)) (c : Codeword C)
    (j : Fin (c.val.length - 1)) : 0 < rootDelay C (some ⟨c, j⟩) :=
  List.length_pos_iff.mpr (remainder_internal_ne_nil C c j)

/-- Stepping one step along an internal petal reduces `rootDelay` by `1`. -/
@[simp] theorem rootDelay_next (C : Finset (List α)) (c : Codeword C)
    (j : Fin (c.val.length - 1)) :
    rootDelay C (after C c (j.val + 1)) = rootDelay C (some ⟨c, j⟩) - 1 := by
  simp only [rootDelay_def, remainder_after_succ, List.length_tail]

/-- Entering petal `c` from the centre leaves `c.val.length - 1` internal steps to the root. -/
@[simp] theorem rootDelay_enter (C : Finset (List α)) (c : Codeword C) :
    rootDelay C (after C c 0) = c.val.length - 1 := by
  simp [rootDelay_def]

/-- When all codewords have length at most `k ≥ 1`, every state has `rootDelay` strictly less
than `k`. -/
theorem rootDelay_lt (C : Finset (List α)) (k : ℕ) (hk : 1 ≤ k)
    (hbound : ∀ c ∈ C, c.length ≤ k) (s : State C) : rootDelay C s < k := by
  cases s with
  | none => simp only [rootDelay_def, remainder_none, List.length_nil]; omega
  | some p =>
    obtain ⟨c, j⟩ := p
    have hc := hbound c.val c.property
    simp only [rootDelay_def, remainder_some, List.length_drop]
    omega

/-- Before its first root visit, a walk is deterministic down to `none`. -/
theorem walks_to_root (C : Finset (List α)) (y : State C → ℕ)
    (n : ℕ) (s : State C) (hn : rootDelay C s ≤ n) :
    walks C y n s = walks C y (n - rootDelay C s) none := by
  induction n generalizing s with
  | zero =>
    cases s with
    | none => rfl
    | some s =>
      obtain ⟨c, j⟩ := s
      have hp := rootDelay_internal_pos C c j
      omega
  | succ n ih =>
    cases s with
    | none => simp
    | some s =>
      obtain ⟨c, j⟩ := s
      have hp := rootDelay_internal_pos C c j
      have hnext : rootDelay C (after C c (j.val + 1)) ≤ n := by
        rw [rootDelay_next]
        omega
      rw [walks_succ_some, ih _ hnext, rootDelay_next]
      congr 1
      omega

/-- A root walk of length `n ≥ k` completes its first chosen petal back at `none`. -/
theorem walks_root_renewal (C : Finset (List α)) (y : State C → ℕ)
    (k n : ℕ) (hk : 1 ≤ k) (hpos : ∀ c ∈ C, 0 < c.length)
    (hbound : ∀ c ∈ C, c.length ≤ k) (hn : k ≤ n) :
    walks C y n none = ∑ c : Codeword C, walks C y (n - c.val.length) none := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [walks_succ_none]
  apply Finset.sum_congr rfl
  intro c _
  have hc := hbound c.val c.property
  have hp := hpos c.val c.property
  rw [walks_to_root C y m (after C c 0) (by simp; omega), rootDelay_enter]
  congr 1
  omega

/-- Finite first-petal renewal identity for weighted unlabelled walks starting from any state `s`
at length `n ≥ 2 * k - 1`. -/
theorem walks_renewal (C : Finset (List α)) (y : State C → ℕ)
    (k n : ℕ) (hk : 1 ≤ k) (hpos : ∀ c ∈ C, 0 < c.length)
    (hbound : ∀ c ∈ C, c.length ≤ k) (hn : 2 * k - 1 ≤ n) (s : State C) :
    walks C y n s = ∑ c : Codeword C, walks C y (n - c.val.length) s := by
  have hs := rootDelay_lt C k hk hbound s
  rw [walks_to_root C y n s (by omega),
    walks_root_renewal C y k (n - rootDelay C s) hk hpos hbound (by omega)]
  apply Finset.sum_congr rfl
  intro c _
  have hc := hbound c.val c.property
  rw [walks_to_root C y (n - c.val.length) s (by omega)]
  congr 1
  omega

end UnlabelledWalks

section MatrixRenewal

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Unlabelled adjacency matrix `∑ a : α, transition C [a]` of the literal flower automaton,
counting parallel root loops with multiplicity. -/
def adjacency (C : Finset (List α)) : Matrix (State C) (State C) ℕ :=
  ∑ a : α, transition C [a]

/-- Definitional unfolding of `adjacency`. -/
theorem adjacency_def (C : Finset (List α)) :
    adjacency C = ∑ a : α, transition C [a] := rfl

/-- Entrywise evaluation of `adjacency C`. -/
theorem adjacency_apply (C : Finset (List α)) (s t : State C) :
    adjacency C s t = ∑ a : α, transition C [a] s t := by
  simp [adjacency_def, Matrix.sum_apply]

/-- Multiplying a terminal weight vector `y` by `adjacency C` equals `walks C y 1`. -/
theorem adjacency_mulVec (C : Finset (List α)) (hpos : ∀ c ∈ C, 0 < c.length)
    (y : State C → ℕ) (s : State C) :
    (adjacency C).mulVec y s = walks C y 1 s := by
  simp only [adjacency_def, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  cases s with
  | none =>
    simp only [transition_apply, ways_cons_root, ways_nil, walks_succ_none, walks_zero,
      Finset.sum_mul]
    conv_lhs =>
      arg 2
      ext a
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    have hp := hpos c.val c.property
    cases hc : c.val with
    | nil => simp [hc] at hp
    | cons a tail =>
      simp only [List.head?_cons, Option.some.injEq]
      rw [Finset.sum_comm]
      simp only [ite_mul, zero_mul, one_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
  | some s =>
    obtain ⟨c, j⟩ := s
    have hp := remainder_internal_ne_nil C c j
    cases hr : remainder C (some ⟨c, j⟩) with
    | nil => exact (hp hr).elim
    | cons a tail =>
      simp only [transition_apply, ways_cons_internal, ways_nil, walks_succ_some, walks_zero, hr,
        List.head?_cons, Option.some.injEq]
      rw [Finset.sum_comm]
      simp only [ite_mul, zero_mul, one_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]

/-- Length-`n` weighted walk counts equal `(adjacency C ^ n).mulVec y`. -/
theorem walks_eq_mulVec_power (C : Finset (List α))
    (hpos : ∀ c ∈ C, 0 < c.length) (y : State C → ℕ) (n : ℕ) :
    walks C y n = (adjacency C ^ n).mulVec y := by
  induction n with
  | zero => funext s; simp
  | succ n ih =>
    funext s
    have hstep : walks C y (n + 1) s = walks C (walks C y n) 1 s := by
      cases s with
      | none => rfl
      | some s => obtain ⟨c, j⟩ := s; rfl
    rw [hstep, ← adjacency_mulVec C hpos, ih, Matrix.mulVec_mulVec, pow_succ']

private theorem mulVec_delta {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℕ) (s t : ι) :
    M.mulVec (fun q => if q = t then 1 else 0) s = M s t := by
  simp only [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Finite first-petal deletion/insertion matrix recurrence `A ^ n = ∑ c ∈ C, A ^ (n - |c|)` for
all `n ≥ 2 * k - 1`, without unique decipherability. -/
theorem adjacency_renewal (C : Finset (List α)) (k n : ℕ) (hk : 1 ≤ k)
    (hpos : ∀ c ∈ C, 0 < c.length) (hbound : ∀ c ∈ C, c.length ≤ k) (hn : 2 * k - 1 ≤ n) :
    adjacency C ^ n = ∑ c ∈ C, adjacency C ^ (n - c.length) := by
  ext s t
  have h := walks_renewal C (fun q => if q = t then 1 else 0) k n hk hpos hbound hn s
  simp only [walks_eq_mulVec_power C hpos, mulVec_delta] at h
  simp only [Matrix.sum_apply]
  rw [← Finset.sum_coe_sort C]
  exact h

/-- Weighted endpoint-preserving renewal identity `x ⬝ᵥ (A ^ n).mulVec y = ∑ c ∈ C, ...` for
arbitrary nonnegative endpoint weights `x, y` and `n ≥ 2 * k - 1`. -/
theorem weighted_adjacency_renewal (C : Finset (List α)) (x y : State C → ℕ)
    (k n : ℕ) (hk : 1 ≤ k) (hpos : ∀ c ∈ C, 0 < c.length)
    (hbound : ∀ c ∈ C, c.length ≤ k) (hn : 2 * k - 1 ≤ n) :
    x ⬝ᵥ (adjacency C ^ n).mulVec y =
      ∑ c ∈ C, x ⬝ᵥ (adjacency C ^ (n - c.length)).mulVec y := by
  simp only [dotProduct, ← walks_eq_mulVec_power C hpos y]
  rw [← Finset.sum_coe_sort C]
  simp_rw [walks_renewal C y k n hk hpos hbound hn, Finset.mul_sum]
  exact Finset.sum_comm

/-- Specialization of `weighted_adjacency_renewal` at the horizon `n = 2 * k - 1`. -/
theorem weighted_adjacency_renewal_at_bound (C : Finset (List α))
    (x y : State C → ℕ) (k : ℕ) (hk : 1 ≤ k)
    (hpos : ∀ c ∈ C, 0 < c.length) (hbound : ∀ c ∈ C, c.length ≤ k) :
    x ⬝ᵥ (adjacency C ^ (2 * k - 1)).mulVec y =
      ∑ c ∈ C, x ⬝ᵥ (adjacency C ^ (2 * k - 1 - c.length)).mulVec y :=
  weighted_adjacency_renewal C x y k (2 * k - 1) hk hpos hbound le_rfl

end MatrixRenewal

end FlowerAutomaton

end Papers.arxiv_2609_30817
