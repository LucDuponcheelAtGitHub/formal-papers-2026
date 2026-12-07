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

public import Papers.arxiv_2609_30817.HubLowerMachine
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Section 5 Non-Overlapping Alignment Packing Lower Bound (`arXiv:2609.30817v2`)

Disjointness and `(k + 1)`-separation of occurrences of `forbidden k = a^{k-1} b` in distinct
residue classes modulo `k`, yielding the quadratic lower bound `k^2 + k - 1 ≤ w.length` for any
word covering all `k` residue classes or killing every state `free r` (`r < k`).

## Main declarations

* `Papers.arxiv_2609_30817.HubLower.occurrence_letter`,
  `Papers.arxiv_2609_30817.HubLower.occurrence_a`,
  `Papers.arxiv_2609_30817.HubLower.occurrence_b`
* `Papers.arxiv_2609_30817.HubLower.occurrences_disjoint`,
  `Papers.arxiv_2609_30817.HubLower.different_residues_separated`
* `Papers.arxiv_2609_30817.HubLower.alignment_lower_bound`,
  `Papers.arxiv_2609_30817.HubLower.killing_length_lower`

## Source correspondence

* `code-bounds-proof.tex` (Section 5, ,
  disjointness and alignment packing lower bound $|z| \ge (k - 1)(k + 1) + k = k^2 + k - 1$).
* `anc/proof/Proof/HubLowerPacking.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817.HubLower

open Counter

/-- An occurrence of `forbidden k` at index `j` determines the letters `w[j + t]` for `t < k`. -/
theorem occurrence_letter (k : ℕ) (hk : 1 ≤ k) (w : List Bool) (j : ℕ)
    (h : Occurs k w j) (t : ℕ) (ht : t < k) :
    w[j + t]'(by have := occurs_bound k hk w j h; omega) =
      (forbidden k)[t]'(by rw [forbidden_length k hk]; exact ht) := by
  obtain ⟨u, v, rfl, rfl⟩ := (Occurs_iff k w j).mp h
  rw [List.getElem_append_left (by simp [forbidden_length k hk]; omega)]
  rw [List.getElem_append_right (by omega)]
  simp

/-- The first `k - 1` positions of an occurrence of `forbidden k` at `j` equal `false` (`a`). -/
theorem occurrence_a (k : ℕ) (hk : 1 ≤ k) (w : List Bool) (j : ℕ)
    (h : Occurs k w j) (t : ℕ) (ht : t < k - 1) :
    w[j + t]'(by have := occurs_bound k hk w j h; omega) = false := by
  rw [occurrence_letter k hk w j h t (by omega)]
  simp [forbidden_def, List.getElem_append_left, ht]

/-- The final position `j + (k - 1)` of an occurrence of `forbidden k` at `j` equals `true`
(`b`). -/
theorem occurrence_b (k : ℕ) (hk : 1 ≤ k) (w : List Bool) (j : ℕ)
    (h : Occurs k w j) :
    w[j + (k - 1)]'(by have := occurs_bound k hk w j h; omega) = true := by
  rw [occurrence_letter k hk w j h (k - 1) (by omega)]
  simp [forbidden_def, List.getElem_append_right]

/-- Two distinct occurrences of `forbidden k = a^{k-1} b` cannot overlap. -/
theorem occurrences_disjoint (k : ℕ) (hk : 2 ≤ k) (w : List Bool) (i j : ℕ)
    (hi : Occurs k w i) (hj : Occurs k w j) (hlt : i < j) : i + k ≤ j := by
  by_contra hn
  let t := i + (k - 1) - j
  have ht : t < k - 1 := by
    dsimp [t]
    omega
  have he : i + (k - 1) = j + t := by
    dsimp [t]
    omega
  have hb := occurrence_b k (by omega) w i hi
  have ha := occurrence_a k (by omega) w j hj t ht
  have hb' : w[j + t]'(by have := occurs_bound k (by omega) w j hj; omega) = true := by
    simpa only [he] using hb
  rw [ha] at hb'
  contradiction

/-- Occurrences of `forbidden k` in distinct residue classes modulo `k` are separated by at
least `k + 1` positions. -/
theorem different_residues_separated (k : ℕ) (hk : 2 ≤ k) (w : List Bool) (i j : ℕ)
    (hi : Occurs k w i) (hj : Occurs k w j) (hlt : i < j)
    (hne : i % k ≠ j % k) : i + (k + 1) ≤ j := by
  have hd := occurrences_disjoint k hk w i j hi hj hlt
  have hneq : i + k ≠ j := by
    rintro rfl
    simp at hne
  omega

/-- Covering all `k` residue classes modulo `k` with occurrences of `forbidden k` forces
`k^2 + k - 1 ≤ w.length`. -/
theorem alignment_lower_bound (k : ℕ) (hk : 2 ≤ k) (w : List Bool)
    (hcover : ∀ r : Fin k, ∃ j, j % k = r.val ∧ Occurs k w j) :
    k ^ 2 + k - 1 ≤ w.length := by
  classical
  choose f hmod hocc using hcover
  let d := k + 1
  let buckets := (w.length - k) / d + 1
  have hfbound (r : Fin k) : f r ≤ w.length - k := by
    have := occurs_bound k (by omega) w (f r) (hocc r)
    omega
  let bucket : Fin k → Fin buckets := fun r ↦
    ⟨f r / d, Nat.lt_succ_of_le (Nat.div_le_div_right (hfbound r))⟩
  have hf_inj : Function.Injective f := by
    intro r s h
    apply Fin.ext
    rw [← hmod r, ← hmod s, h]
  have hb_inj : Function.Injective bucket := by
    intro r s he
    have hdiv : f r / d = f s / d := congrArg Fin.val he
    apply hf_inj
    have hrm := Nat.mod_lt (f r) (show 0 < d by dsimp [d]; omega)
    have hsm := Nat.mod_lt (f s) (show 0 < d by dsimp [d]; omega)
    have hr := Nat.mod_add_div (f r) d
    have hs := Nat.mod_add_div (f s) d
    rw [hdiv] at hr
    by_contra hne
    have hrs : (r : ℕ) ≠ s.val := by
      intro h
      exact hne (congrArg f (Fin.ext h))
    have hres : f r % k ≠ f s % k := by simpa [hmod] using hrs
    rcases lt_or_gt_of_ne hne with h | h
    · have hg := different_residues_separated k hk w (f r) (f s) (hocc r) (hocc s) h hres
      change f r + d ≤ f s at hg
      omega
    · have hg := different_residues_separated k hk w (f s) (f r) (hocc s) (hocc r) h hres.symm
      change f s + d ≤ f r at hg
      omega
  have hcard : k ≤ buckets := by simpa using Fintype.card_le_of_injective bucket hb_inj
  have hlen : k ≤ w.length := by
    have h := occurs_bound k (by omega) w (f ⟨0, by omega⟩) (hocc ⟨0, by omega⟩)
    omega
  have hmul := Nat.div_mul_le_self (w.length - k) d
  have hm : (k - 1) * d ≤ ((w.length - k) / d) * d := by
    apply Nat.mul_le_mul_right d
    dsimp [buckets] at hcard
    omega
  have hl := Nat.sub_add_cancel hlen
  have hk1 : k - 1 + 1 = k := by omega
  dsimp [d] at hmul hm
  have hx : k ^ 2 + k - 1 ≤ k ^ 2 + k := Nat.sub_le _ _
  have hid : k ^ 2 + k - 1 + 1 = k ^ 2 + k := Nat.sub_add_cancel (by nlinarith)
  nlinarith

/-- Any word killing every state `free r` (`r < k`) has length at least `k^2 + k - 1`. -/
theorem killing_length_lower (k : ℕ) (hk : 2 ≤ k) (w : List Bool)
    (hkill : ∀ r, r < k → run k (free r) w = none) : k ^ 2 + k - 1 ≤ w.length := by
  apply alignment_lower_bound k hk w
  intro r
  exact initial_failure k hk w r.val r.isLt (hkill r.val r.isLt)

end Papers.arxiv_2609_30817.HubLower
