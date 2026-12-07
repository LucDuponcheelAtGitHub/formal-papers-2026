module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu Mandal, Pallabi Manna, "The
   Distance Laplacian and Distance Signless Laplacian Spectra of $\mathcal{C}$-Graphs",
   arXiv:2610.08599, https://arxiv.org/abs/2610.08599. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistinctEigenvalues
public import Papers.arxiv_2610_08599.CGraph
public import Papers.arxiv_2610_08599.DiameterAndMaster
public import Papers.arxiv_2610_08599.LaplacianSpectrum

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distance Laplacian Multiplicities, Distinct Eigenvalues, and Characteristic Polynomials

This module formalizes Sections 3.3–3.5 of `arXiv:2610.08599` for the distance Laplacian matrix
`D^L(G)` (`SimpleGraph.distLapMatrix`) of connected $\mathcal{C}$-graphs `cGraph α` and finite
connected graphs of diameter at most `2`:

1. **Eigenvalue multiplicity formula (`thm:multformula`, `thm:multofn`)**:
   `count_zero_roots_charpoly_distLapMatrix_cGraph`, repaired `distLapMult_eq_sum_births`,
   `distLapMult_eq_sum_births_of_ne_two_mul`, counterexamples at `θ = 2n`, exact multiplicity
   `distLapMult_card_vertices` of `n = ∑ i, α i`, and checks on `C(4, 3, 2, 2)` and `C(3, 5)`.
2. **Distinct eigenvalue counts and sharpness (`thm:distincteig`)**:
   `s(D^L(cGraph α)) = s(L(cGraph α))`, inductive bounds `m ≤ s(L(cGraph α)) ≤ 2m - 1`,
   `D^L` bounds (`roots.toFinset.card` and `(spectrum ℝ _).ncard`), sharpness families
   `C(a, 1, ..., 1)`, `C(α₁, α₂)` (with counterexamples `C(1, 1)`, `C(2, 1)`),
   `C(1, 2, ..., 2^(m-1))`, `C(5, 2, 3, 4, 2, 8)`, and constant sequences `C(p, ..., p)`.
3. **Master reflection polynomial identity and cospectrality (`thm:polymaster`)**:
   `charpoly_distLapMatrix_eq_psi_comp` (plus `/ₘ` and `/` forms) and
   `distLapMatrix_charpoly_eq_iff_lapMatrix_charpoly_eq` (with cograph specialization).
4. **Repaired explicit characteristic polynomial (`thm:polyexplicit`) and counterexamples**:
   `charpoly_distLapMatrix_cGraph`, factored/expanded `C(4, 3, 2, 2)` check,
   `printedDistLapPolyFormula`, and counterexamples on `C(4, 3, 2, 2)` and `C(1, 3, 1, 2)`.

## Source correspondence (`ArXiv.tex`, `arXiv:2610.08599`)

- Theorem 3.9 (`ArXiv.tex:244–254`): `count_zero_roots_charpoly_distLapMatrix_cGraph`,
  `distLapMult_eq_sum_births`, `distLapMult_eq_sum_births_of_ne_two_mul`,
  `printedMultSum_ne_distLapMult_at_two_mul`, `ex_4_3_2_2_multformula_at_twenty_two`.
- Theorem 3.10 (`ArXiv.tex:256–269`): `distLapMult_card_vertices`,
  `ex_multofn_4_3_2_2_and_3_5`.
- Theorem 3.13 and Example 3.14 (`ArXiv.tex:275–294`): `card_distinctDistLapEigenvalues_eq_lap`,
  `ncard_spectrum_distLapMatrix_cGraph_eq_lap`, `card_distinctLapEigenvalues_bounds`,
  `card_distinctDistLapEigenvalues_bounds`, `ncard_spectrum_distLapMatrix_cGraph_bounds`,
  `card_distinctDistLapEigenvalues_tail_ones`, `ex_5_1_1_1_distinct_eq_four`,
  `card_distinctDistLapEigenvalues_two`, `ex_3_5_distinct_eq_three`,
  `ex_1_1_and_2_1_distinct_eq_two`, `card_distinctDistLapEigenvalues_pow_two`,
  `ex_5_2_3_4_2_8_distinct_eq_eleven`, `roots_toFinset_lapMatrix_cGraph_const`,
  `card_distinctDistLapEigenvalues_const`, `ex_const_distinct_eigenvalues`.
- Theorem 3.15 and cospectrality (`ArXiv.tex:303–317, 349–352`):
  `charpoly_distLapMatrix_eq_psi_comp`, `charpoly_distLapMatrix_eq_divByMonic_X`,
  `charpoly_distLapMatrix_eq_divByMonic_sub`, `charpoly_distLapMatrix_eq_div`,
  `distLapMatrix_charpoly_eq_iff_lapMatrix_charpoly_eq`,
  `distLapMatrix_charpoly_eq_iff_lapMatrix_charpoly_eq_of_isCograph`.
- Theorem 3.16 and `C(4, 3, 2, 2)` expansion (Example 3.17, `ArXiv.tex:319–343`):
  `charpoly_distLapMatrix_cGraph`, `ex_4_3_2_2_distLap_charpoly_expanded`,
  `printedDistLapPolyFormula`, `printedDistLapPolyFormula_ne_charpoly_4_3_2_2`,
  `printedDistLapPolyFormula_ne_charpoly_1_3_1_2`.

## Formalization Notes

- Theorem 3.9 (`ArXiv.tex:245–248`): stated for all `θ ≠ 0` without `θ ≠ 2n`
  (equivalently, without excluding the `(b, v) = (m, 0)` birth whose propagated value `0` is
  dropped from `spec*(L(G))`). At `θ = 2n ≠ 0`, `mult_{D^L}(2n) = 0` while the unrestricted
  sum equals `1`.
- Example 3.14 (Section 3.4, `ArXiv.tex:292`): claims `s(D^L(C(α₁, α₂))) = 3 = 2m - 1` always for
  `m = 2`; fails whenever `α₂ = 1`, where `C(α₁, 1)` is complete and `s(D^L) = 2` (witnessed on
  `C(1, 1)` and `C(2, 1)`).
- Theorem 3.16 (`ArXiv.tex:322`): starts the `v = 0` product at `b = 2` up to `m`
  instead of `(x - (2n - λ(1, 0)))^{α₁} · ∏_{2 ≤ b ≤ m - 1} (x - (2n - λ(b, 0)))`, omitting
  `α₁` copies of `x - (2n - λ(1, 0))` and inserting the spurious factor `x - 2n` (witnessed on
  `C(4, 3, 2, 2)` and `C(1, 3, 1, 2)`).
- Section 3.5 (`ArXiv.tex:352`): writes "Lemma" citing Theorem 3.1 where Lemma 2.2 / Theorem 3.15
  is intended.
-/

public section

namespace Papers.arxiv_2610_08599

open scoped Matrix Polynomial

/-! ### 1. Eigenvalue Multiplicity Formula (`thm:multformula`, `thm:multofn`) -/

section MultiplicityFormula

private lemma propagatedLapEigNat_eq_ite {m : ℕ} (α : Fin m → ℕ) (i : Fin m) (v : ℕ) :
    propagatedLapEigNat α i v =
      let tail := ∑ j : Fin m, if i.1 < j.1 ∧ j.1 % 2 = i.1 % 2 then α j else 0
      if (m - (i.1 + 1)) % 2 = 0 then v + tail else (∑ j : Fin m, α j) - (v + tail) := by
  simp [propagatedLapEigNat_def, Nat.even_iff]

private lemma propagatedLapEig_zero_eq_coe {m : ℕ} (α : Fin m → ℕ) (i : Fin m) :
    propagatedLapEig α i 0 = (propagatedLapEigNat α i 0 : ℝ) := by
  simpa using propagatedLapEig_eq_coe α i (Nat.zero_le _)

private lemma multiset_count_finset_sum {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (g : ι → Multiset α) (a : α) :
    (∑ i ∈ s, g i).count a = ∑ i ∈ s, (g i).count a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Multiset.count_add, ih, Finset.sum_insert hi]

private lemma multiset_count_natCast (s : Multiset ℕ) (k : ℕ) :
    (s.map (Nat.cast : ℕ → ℝ)).count (k : ℝ) = s.count k :=
  Multiset.count_map_eq_count' (Nat.cast : ℕ → ℝ) s Nat.cast_injective k

private lemma birth_count {m : ℕ} (α : Fin m → ℕ) (i : Fin m) (μ : ℝ) :
    (if i.1 = 0 then Multiset.replicate (α i) (propagatedLapEig α i 0)
      else propagatedLapEig α i 0 ::ₘ
        Multiset.replicate (α i - 1) (propagatedLapEig α i (partialSum α i.1))).count μ =
      (if propagatedLapEig α i 0 = μ then if i.1 = 0 then α i else 1 else 0) +
        (if i.1 ≠ 0 ∧ propagatedLapEig α i (partialSum α i.1) = μ then α i - 1 else 0) := by
  classical
  by_cases hi0 : i.1 = 0
  · by_cases h1 : propagatedLapEig α i 0 = μ <;> simp [hi0, h1, Multiset.count_replicate]
  · by_cases h1 : propagatedLapEig α i 0 = μ
    · by_cases h2 : propagatedLapEig α i (partialSum α i.1) = μ <;>
        simp [hi0, h1, h2, Multiset.count_replicate, Nat.add_comm]
    · have h1' : μ ≠ propagatedLapEig α i 0 := Ne.symm h1
      by_cases h2 : propagatedLapEig α i (partialSum α i.1) = μ <;>
        simp [hi0, h1, h1', h2, Multiset.count_replicate]

private lemma propagatedLapEig_last_zero {m : ℕ} (hm : 1 ≤ m) (α : Fin m → ℕ) :
    propagatedLapEig α ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ 0 = 0 := by
  rw [propagatedLapEig_def]
  have hev : Even (m - (m - 1 + 1)) := by rw [show m - (m - 1 + 1) = 0 by omega]; decide
  have htail :
      ∑ j : Fin m, (if m - 1 < j.1 ∧ j.1 % 2 = (m - 1) % 2 then (α j : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hnot : ¬ (m - 1 < j.1 ∧ j.1 % 2 = (m - 1) % 2) := by have := j.isLt; omega
      simp only [hnot, ↓reduceIte]
  simp [hev, htail]

private lemma partialSum_add_tail_add_self_le {m : ℕ} (α : Fin m → ℕ) (i : Fin m) :
    partialSum α i.1 +
        (∑ j : Fin m, if i.1 < j.1 ∧ j.1 % 2 = i.1 % 2 then α j else 0) + α i ≤
      ∑ j : Fin m, α j := by
  rw [partialSum_def, ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ i),
    ← Finset.sum_erase_add (s := Finset.univ)
      (f := fun j : Fin m ↦ if j.1 < i.1 then α j else 0) (a := i) (Finset.mem_univ i),
    ← Finset.sum_erase_add (s := Finset.univ)
      (f := fun j : Fin m ↦ if i.1 < j.1 ∧ j.1 % 2 = i.1 % 2 then α j else 0) (a := i)
      (Finset.mem_univ i)]
  have h01 : (if i.1 < i.1 then α i else 0) = 0 := by simp
  have h02 : (if i.1 < i.1 ∧ i.1 % 2 = i.1 % 2 then α i else 0) = 0 := by simp
  rw [h01, h02, add_zero, add_zero, ← Finset.sum_add_distrib]
  have hle :
      ∑ j ∈ Finset.univ.erase i,
          ((if j.1 < i.1 then α j else 0) +
            (if i.1 < j.1 ∧ j.1 % 2 = i.1 % 2 then α j else 0)) ≤
        ∑ j ∈ Finset.univ.erase i, α j :=
    Finset.sum_le_sum fun j _ ↦ by split_ifs <;> omega
  omega

private lemma lapMatrix_cGraph_roots_split_last {m : ℕ} (hm : 2 ≤ m) {α : Fin m → ℕ}
    (hα : ∀ i, 1 ≤ α i) :
    let last : Fin m := ⟨m - 1, by omega⟩
    let birth (i : Fin m) : Multiset ℝ :=
      if i.1 = 0 then Multiset.replicate (α i) (propagatedLapEig α i 0)
      else propagatedLapEig α i 0 ::ₘ
        Multiset.replicate (α i - 1) (propagatedLapEig α i (partialSum α i.1))
    ((cGraph α).lapMatrix ℝ).charpoly.roots =
      0 ::ₘ ((∑ i ∈ Finset.univ.erase last, birth i) +
        Multiset.replicate (α last - 1) (propagatedLapEig α last (partialSum α last.1))) := by
  intro last birth
  rw [roots_charpoly_lapMatrix_cGraph_eq_closedForm (by omega) hα]
  change ∑ i : Fin m, birth i = _
  rw [← Finset.sum_erase_add Finset.univ birth (Finset.mem_univ last)]
  have hlast_ne : last.1 ≠ 0 := by simp [last]; omega
  have hlast_zero : propagatedLapEig α last 0 = 0 := propagatedLapEig_last_zero (by omega) α
  have hbirth_last : birth last =
      0 ::ₘ Multiset.replicate (α last - 1) (propagatedLapEig α last (partialSum α last.1)) := by
    simp [birth, hlast_ne, hlast_zero]
  rw [hbirth_last, Multiset.add_cons]

/-- **Theorem (`thm:multformula`, `θ = 0` case)**: for every connected $\mathcal{C}$-graph
`cGraph α` (`2 ≤ m`, `Even m`, `∀ i, 1 ≤ α i`), `0` has multiplicity `1` in
`((cGraph α).distLapMatrix ℝ).charpoly.roots`. -/
theorem count_zero_roots_charpoly_distLapMatrix_cGraph {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m)
    {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) :
    ((cGraph α).distLapMatrix ℝ).charpoly.roots.count (0 : ℝ) = 1 :=
  (distLapMatrix_eigenvalues_cGraph_spec hm hm_even hα).1

/-- **Theorem (`thm:multformula`, repaired for all `θ ≠ 0`)**: for every connected
$\mathcal{C}$-graph `cGraph α` (`2 ≤ m`, `Even m`, `∀ i, 1 ≤ α i`) and every `θ ≠ 0`,
the multiplicity of `θ` in `((cGraph α).distLapMatrix ℝ).charpoly.roots` equals the sum over all
births `(i, v)` of `thm:closedform` excluding the `(i.1 + 1 = m, v = 0)` birth (whose propagated
value `0` is removed in `spec*(L(cGraph α))`). -/
theorem distLapMult_eq_sum_births {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m) {α : Fin m → ℕ}
    (hα : ∀ i, 1 ≤ α i) {θ : ℝ} (hθ : θ ≠ 0) :
    let n : ℝ := ((∑ j : Fin m, α j : ℕ) : ℝ)
    ((cGraph α).distLapMatrix ℝ).charpoly.roots.count θ =
      ∑ i : Fin m,
        ((if i.1 + 1 < m ∧ propagatedLapEig α i 0 = 2 * n - θ then
            if i.1 = 0 then α i else 1
          else 0) +
         (if i.1 ≠ 0 ∧ propagatedLapEig α i (partialSum α i.1) = 2 * n - θ then
            α i - 1
          else 0)) := by
  classical
  intro n
  let last : Fin m := ⟨m - 1, by omega⟩
  let birth (i : Fin m) : Multiset ℝ :=
    if i.1 = 0 then Multiset.replicate (α i) (propagatedLapEig α i 0)
    else propagatedLapEig α i 0 ::ₘ
      Multiset.replicate (α i - 1) (propagatedLapEig α i (partialSum α i.1))
  let R : Multiset ℝ :=
    (∑ i ∈ Finset.univ.erase last, birth i) +
      Multiset.replicate (α last - 1) (propagatedLapEig α last (partialSum α last.1))
  have hDL : ((cGraph α).distLapMatrix ℝ).charpoly.roots = 0 ::ₘ R.map (fun μ ↦ 2 * n - μ) := by
    rw [roots_charpoly_distLapMatrix_cGraph hm hm_even hα,
      lapMatrix_cGraph_roots_split_last hm hα, Multiset.erase_cons_head]
  have hinj : Function.Injective (fun μ : ℝ ↦ 2 * n - μ) := fun a b hab ↦ by linarith
  have hmap_count : (R.map (fun μ ↦ 2 * n - μ)).count θ = R.count (2 * n - θ) := by
    conv_lhs => rw [show θ = 2 * n - (2 * n - θ) by ring]
    exact Multiset.count_map_eq_count' (fun μ ↦ 2 * n - μ) R hinj (2 * n - θ)
  rw [hDL, Multiset.count_cons_of_ne hθ, hmap_count]
  dsimp [R]
  rw [Multiset.count_add, multiset_count_finset_sum, ← Finset.sum_erase_add Finset.univ _
    (Finset.mem_univ last)]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ last := (Finset.mem_erase.mp hi).1
    have hilt : i.1 + 1 < m := by have : i.1 ≠ m - 1 := fun h ↦ hne (Fin.ext h); omega
    rw [birth_count]; simp [hilt]
  · have hnot : ¬ (last.1 + 1 < m) := by simp [last]; omega
    have hne0 : last.1 ≠ 0 := by simp [last]; omega
    by_cases h2 : propagatedLapEig α last (partialSum α last.1) = 2 * n - θ <;>
      simp [hnot, hne0, h2, Multiset.count_replicate, eq_comm]

/-- **Theorem (`thm:multformula`, literal birth-sum form for `θ ∉ {0, 2n}`)**: when `θ ≠ 0` and
`θ ≠ 2n`, the `(i.1 + 1 = m, v = 0)` birth contributes `0`, so the unrestricted sum over all
`thm:closedform` births equals `((cGraph α).distLapMatrix ℝ).charpoly.roots.count θ`. -/
theorem distLapMult_eq_sum_births_of_ne_two_mul {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m)
    {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) {θ : ℝ} (hθ0 : θ ≠ 0)
    (hθ2n : θ ≠ 2 * ((∑ j : Fin m, α j : ℕ) : ℝ)) :
    let n : ℝ := ((∑ j : Fin m, α j : ℕ) : ℝ)
    ((cGraph α).distLapMatrix ℝ).charpoly.roots.count θ =
      ∑ i : Fin m,
        ((if propagatedLapEig α i 0 = 2 * n - θ then
            if i.1 = 0 then α i else 1
          else 0) +
         (if i.1 ≠ 0 ∧ propagatedLapEig α i (partialSum α i.1) = 2 * n - θ then
            α i - 1
          else 0)) := by
  intro n
  rw [distLapMult_eq_sum_births hm hm_even hα hθ0]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [n]
  congr 1
  by_cases hilt : i.1 + 1 < m
  · simp only [hilt, true_and]
  · have hilast : i = ⟨m - 1, by omega⟩ := by
      apply Fin.ext; change i.1 = m - 1; have := i.isLt; omega
    have hzero : propagatedLapEig α i 0 = 0 := by
      rw [hilast]; exact propagatedLapEig_last_zero (by omega : 1 ≤ m) α
    have hne : (0 : ℝ) ≠ 2 * ((∑ j : Fin m, α j : ℕ) : ℝ) - θ := fun h ↦ hθ2n (by linarith)
    simp only [hilt, false_and, ↓reduceIte, hzero, hne]

/-- Counterexample to the unrestricted `θ ≠ 0` wording of `thm:multformula`: for every connected
$\mathcal{C}$-graph `cGraph α`, `θ = 2n ≠ 0` has multiplicity `0` in `D^L(cGraph α)`, whereas
the unrestricted sum over all `thm:closedform` births evaluates to `1`. -/
theorem printedMultSum_ne_distLapMult_at_two_mul {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m)
    {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) :
    let n : ℝ := ((∑ j : Fin m, α j : ℕ) : ℝ)
    2 * n ≠ 0 ∧
      ((cGraph α).distLapMatrix ℝ).charpoly.roots.count (2 * n) = 0 ∧
      (∑ i : Fin m,
        ((if propagatedLapEig α i 0 = 2 * n - (2 * n) then
            if i.1 = 0 then α i else 1
          else 0) +
         (if i.1 ≠ 0 ∧ propagatedLapEig α i (partialSum α i.1) = 2 * n - (2 * n) then
            α i - 1
          else 0))) = 1 := by
  classical
  intro n
  have hnpos : (0 : ℝ) < n := by
    have h0 : 0 < ∑ j : Fin m, α j :=
      lt_of_lt_of_le (hα ⟨0, by omega⟩)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin m)))
    exact Nat.cast_pos.mpr h0
  have h2n_ne : 2 * n ≠ 0 := by linarith
  have hcnt0 : ((cGraph α).distLapMatrix ℝ).charpoly.roots.count (2 * n) = 0 := by
    rw [Multiset.count_eq_zero]
    intro hmem
    have hspec := (distLapMatrix_eigenvalues_cGraph_spec hm hm_even hα).2.2.1 (2 * n) hmem h2n_ne
    have hmin : (1 : ℝ) ≤ (minBlockSize α : ℝ) := by
      exact_mod_cast one_le_minBlockSize (by omega) hα
    rcases hspec with heq | ⟨_, hle⟩ <;> linarith
  have hsum1 :
      (∑ i : Fin m,
        ((if propagatedLapEig α i 0 = 2 * n - (2 * n) then
            if i.1 = 0 then α i else 1
          else 0) +
         (if i.1 ≠ 0 ∧ propagatedLapEig α i (partialSum α i.1) = 2 * n - (2 * n) then
            α i - 1
          else 0))) = 1 := by
    rw [show 2 * n - (2 * n) = (0 : ℝ) by ring]
    have hL := count_zero_roots_charpoly_lapMatrix_cGraph hm hα
    rw [roots_charpoly_lapMatrix_cGraph_eq_closedForm (by omega) hα,
      multiset_count_finset_sum] at hL
    have hcongr :
        (∑ i : Fin m,
          (if i.1 = 0 then Multiset.replicate (α i) (propagatedLapEig α i 0)
            else propagatedLapEig α i 0 ::ₘ
              Multiset.replicate (α i - 1) (propagatedLapEig α i (partialSum α i.1))).count 0) =
          _ := Finset.sum_congr rfl fun i _ ↦ birth_count α i 0
    exact hcongr.symm.trans hL
  exact ⟨h2n_ne, hcnt0, hsum1⟩

/-- Concrete instance of `printedMultSum_ne_distLapMult_at_two_mul` on `C(4, 3, 2, 2)` at
`θ = 22`. -/
theorem ex_4_3_2_2_multformula_at_twenty_two :
    ((cGraph ![4, 3, 2, 2]).distLapMatrix ℝ).charpoly.roots.count (22 : ℝ) = 0 ∧
      (∑ i : Fin 4,
        ((if propagatedLapEig ![4, 3, 2, 2] i 0 = 2 * 11 - (22 : ℝ) then
            if i.1 = 0 then ![4, 3, 2, 2] i else 1
          else 0) +
         (if i.1 ≠ 0 ∧ propagatedLapEig ![4, 3, 2, 2] i (partialSum ![4, 3, 2, 2] i.1) =
              2 * 11 - (22 : ℝ) then
            ![4, 3, 2, 2] i - 1
          else 0))) = 1 := by
  have hα : ∀ i : Fin 4, 1 ≤ (![4, 3, 2, 2] : Fin 4 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hsum : ((∑ j : Fin 4, ![4, 3, 2, 2] j : ℕ) : ℝ) = 11 := by simp [Fin.sum_univ_four]
  have h := printedMultSum_ne_distLapMult_at_two_mul (by decide) (by decide) hα
  rw [hsum] at h
  have h1 : ((cGraph ![4, 3, 2, 2]).distLapMatrix ℝ).charpoly.roots.count (22 : ℝ) = 0 := by
    simpa [show (2 * (11 : ℝ)) = 22 by norm_num] using h.2.1
  have h2 := h.2.2
  simp only [show (2 * 11 - 2 * (11 : ℝ)) = 0 by norm_num] at h2
  simp only [show (2 * 11 - (22 : ℝ)) = 0 by norm_num]
  exact ⟨h1, h2⟩

/-- **Theorem (`thm:multofn`)**: for every connected $\mathcal{C}$-graph `cGraph α` (`2 ≤ m`,
`Even m`, `∀ i, 1 ≤ α i`) on `n = ∑ i, α i` vertices, the multiplicity of `n` in
`((cGraph α).distLapMatrix ℝ).charpoly.roots` equals `α 0` when `m = 2`, and `1` when `m ≥ 4`. -/
theorem distLapMult_card_vertices {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m) {α : Fin m → ℕ}
    (hα : ∀ i, 1 ≤ α i) :
    let n : ℝ := ((∑ i : Fin m, α i : ℕ) : ℝ)
    ((cGraph α).distLapMatrix ℝ).charpoly.roots.count n =
      if m = 2 then α ⟨0, by omega⟩ else 1 := by
  classical
  intro n
  have hsum_ge2 : 2 ≤ ∑ i : Fin m, α i := by
    have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hpair : α ⟨0, by omega⟩ + α ⟨1, by omega⟩ ≤ ∑ i : Fin m, α i := by
      rw [← Finset.sum_pair h01]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have := hα ⟨0, by omega⟩; have := hα ⟨1, by omega⟩; omega
  have hn_pos : (0 : ℝ) < n := by
    change (0 : ℝ) < ((∑ i : Fin m, α i : ℕ) : ℝ); exact_mod_cast (by omega : 0 < ∑ i, α i)
  rw [distLapMult_eq_sum_births_of_ne_two_mul hm hm_even hα hn_pos.ne' (by linarith),
    show 2 * n - n = n by ring]
  let idx : Fin m := ⟨m - 2, by omega⟩
  have hlt_even : ∀ (i : Fin m) (v : ℕ), v ≤ partialSum α i.1 → Even (m - (i.1 + 1)) →
      propagatedLapEigNat α i v < ∑ j : Fin m, α j := fun i v hv hev ↦ by
    rw [propagatedLapEigNat_def]; simp only [hev, ↓reduceIte]
    have := partialSum_add_tail_add_self_le α i; have := hα i; omega
  have hodd_iff : ∀ (i : Fin m) (v : ℕ), ¬ Even (m - (i.1 + 1)) →
      (propagatedLapEigNat α i v = ∑ j : Fin m, α j ↔
        v + (∑ j : Fin m, if i.1 < j.1 ∧ j.1 % 2 = i.1 % 2 then α j else 0) = 0) :=
    fun i v hodd ↦ by
      rw [propagatedLapEigNat_def]; simp only [hodd, ↓reduceIte]
      have := partialSum_add_tail_add_self_le α i; omega
  have h0_iff : ∀ i : Fin m, propagatedLapEig α i 0 = n ↔ i = idx := fun i ↦ by
    rw [propagatedLapEig_zero_eq_coe]
    change (propagatedLapEigNat α i 0 : ℝ) = ((∑ j : Fin m, α j : ℕ) : ℝ) ↔ i = idx
    rw [Nat.cast_inj]
    by_cases hev : Even (m - (i.1 + 1))
    · have hne : propagatedLapEigNat α i 0 ≠ ∑ j : Fin m, α j :=
        (hlt_even i 0 (Nat.zero_le _) hev).ne
      have hne_idx : i ≠ idx := fun h ↦ by
        subst h
        have hodd_m : ¬ Even (m - (m - 2 + 1)) := by
          rw [show m - (m - 2 + 1) = 1 by omega]; decide
        exact hodd_m hev
      simp [hne, hne_idx]
    · rw [hodd_iff i 0 hev, zero_add]
      constructor
      · intro htail; by_contra hne_idx
        have hilt : i.1 + 2 < m := by
          have hne_val : i.1 ≠ m - 2 := fun h ↦ hne_idx (Fin.ext h)
          have hi_even : Even i.1 := by
            rw [Nat.even_sub (by omega)] at hev
            have : ¬ Even (i.1 + 1) := by simpa [hm_even] using hev
            rwa [Nat.even_add_one, not_not] at this
          rcases hm_even with ⟨r, hr⟩; rcases hi_even with ⟨s, hs⟩; omega
        let j0 : Fin m := ⟨i.1 + 2, hilt⟩
        have hj0_pos : 0 < if i.1 < j0.1 ∧ j0.1 % 2 = i.1 % 2 then α j0 else 0 := by
          have hc : i.1 < j0.1 ∧ j0.1 % 2 = i.1 % 2 := by simp [j0]
          simp only [hc]; exact hα j0
        have hle := Finset.single_le_sum
          (f := fun j : Fin m ↦ if i.1 < j.1 ∧ j.1 % 2 = i.1 % 2 then α j else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j0)
        omega
      · intro heq; subst heq
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hnot : ¬ (idx.1 < j.1 ∧ j.1 % 2 = idx.1 % 2) := by
          have hj : j.1 < m := j.isLt; dsimp [idx]; omega
        simp only [hnot, ↓reduceIte]
  have hps_ne : ∀ i : Fin m, ¬ (i.1 ≠ 0 ∧ propagatedLapEig α i (partialSum α i.1) = n) := by
    rintro i ⟨hi0, hval⟩
    rw [propagatedLapEig_eq_coe α i le_rfl] at hval
    change (propagatedLapEigNat α i (partialSum α i.1) : ℝ) = ((∑ j, α j : ℕ) : ℝ) at hval
    rw [Nat.cast_inj] at hval
    by_cases hev : Even (m - (i.1 + 1))
    · exact (hlt_even i (partialSum α i.1) le_rfl hev).ne hval
    · have hz := (hodd_iff i (partialSum α i.1) hev).mp hval
      have hpos := partialSum_pos_of_pos hα (Nat.pos_of_ne_zero hi0) (le_of_lt i.isLt)
      omega
  have hcongr :
      (∑ i : Fin m,
        ((if propagatedLapEig α i 0 = n then if i.1 = 0 then α i else 1 else 0) +
         (if i.1 ≠ 0 ∧ propagatedLapEig α i (partialSum α i.1) = n then α i - 1 else 0))) =
        ∑ i : Fin m, if i = idx then (if idx.1 = 0 then α idx else 1) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hps_ne i, ↓reduceIte, add_zero, h0_iff i]
    by_cases h : i = idx <;> simp [h]
  rw [hcongr, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  by_cases hm2 : m = 2
  · subst hm2; simp [idx]
  · have hidx0 : idx.1 ≠ 0 := by simp [idx]; omega
    simp [hm2, hidx0]

private lemma ex_3_5_hα : ∀ i : Fin 2, 1 ≤ (![3, 5] : Fin 2 → ℕ) i := by
  intro i; fin_cases i <;> decide

/-- Concrete multiplicity checks (`thm:multofn` example, lines 267–269):
- `C(4, 3, 2, 2)` (`m = 4`, `n = 11`): `mult(13) = 5` and `mult(11) = 1`;
- `C(3, 5)` (`m = 2`, `n = 8`): `mult(8) = 3` and exact root multiset
  `{0, 8, 8, 8, 13, 13, 13, 13}`. -/
theorem ex_multofn_4_3_2_2_and_3_5 :
    ((cGraph ![4, 3, 2, 2]).distLapMatrix ℝ).charpoly.roots.count (13 : ℝ) = 5 ∧
      ((cGraph ![4, 3, 2, 2]).distLapMatrix ℝ).charpoly.roots.count (11 : ℝ) = 1 ∧
      ((cGraph ![3, 5]).distLapMatrix ℝ).charpoly.roots.count (8 : ℝ) = 3 ∧
      ((cGraph ![3, 5]).distLapMatrix ℝ).charpoly.roots =
        ({0, 8, 8, 8, 13, 13, 13, 13} : Multiset ℝ) := by
  have h4322 : ((cGraph ![4, 3, 2, 2]).distLapMatrix ℝ).charpoly.roots =
      ({0, 11, 13, 13, 13, 13, 13, 16, 16, 18, 20} : Multiset ℕ).map (Nat.cast : ℕ → ℝ) := by
    rw [ex_4_3_2_2_distLap_roots]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Nat.cast_zero,
      Nat.cast_ofNat]
  have h13 : ((cGraph ![4, 3, 2, 2]).distLapMatrix ℝ).charpoly.roots.count (13 : ℝ) = 5 := by
    rw [h4322, show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, multiset_count_natCast]; decide
  have h11 : ((cGraph ![4, 3, 2, 2]).distLapMatrix ℝ).charpoly.roots.count (11 : ℝ) = 1 := by
    rw [h4322, show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, multiset_count_natCast]; decide
  have h35_nat_L :
      (∑ i : Fin 2,
        (if i.1 = 0 then Multiset.replicate (![3, 5] i) (propagatedLapEigNat ![3, 5] i 0)
         else propagatedLapEigNat ![3, 5] i 0 ::ₘ
           Multiset.replicate (![3, 5] i - 1)
             (propagatedLapEigNat ![3, 5] i (partialSum ![3, 5] i.1)))) =
        ({0, 3, 3, 3, 3, 8, 8, 8} : Multiset ℕ) := by
    rw [Fin.sum_univ_two]
    simp only [propagatedLapEigNat_eq_ite, partialSum_def, Fin.sum_univ_two]
    decide
  have h35_DL_nat : ((cGraph ![3, 5]).distLapMatrix ℝ).charpoly.roots =
      ({0, 8, 8, 8, 13, 13, 13, 13} : Multiset ℕ).map (Nat.cast : ℕ → ℝ) := by
    have hsum : ((∑ i : Fin 2, ![3, 5] i : ℕ) : ℝ) = 8 := by simp [Fin.sum_univ_two]
    rw [roots_charpoly_distLapMatrix_cGraph (by decide) (by decide) ex_3_5_hα,
      roots_charpoly_lapMatrix_cGraph_eq_closedForm_nat (by decide) ex_3_5_hα, h35_nat_L, hsum]
    have hcons :
        (({0, 3, 3, 3, 3, 8, 8, 8} : Multiset ℕ).map (Nat.cast : ℕ → ℝ)) =
          (0 : ℝ) ::ₘ ({3, 3, 3, 3, 8, 8, 8} : Multiset ℕ).map (Nat.cast : ℕ → ℝ) := by
      simp [Multiset.insert_eq_cons]
    rw [hcons, Multiset.erase_cons_head, Multiset.map_map]
    have hmap :
        ({3, 3, 3, 3, 8, 8, 8} : Multiset ℕ).map
            ((fun μ : ℝ ↦ 2 * 8 - μ) ∘ (Nat.cast : ℕ → ℝ)) =
          (({3, 3, 3, 3, 8, 8, 8} : Multiset ℕ).map (fun μ ↦ 16 - μ)).map
            (Nat.cast : ℕ → ℝ) := by
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Function.comp_apply]
      norm_num
    have hnat :
        0 ::ₘ (({3, 3, 3, 3, 8, 8, 8} : Multiset ℕ).map (fun μ ↦ 16 - μ)) =
          ({0, 8, 8, 8, 13, 13, 13, 13} : Multiset ℕ) := by decide
    rw [hmap, ← Nat.cast_zero (R := ℝ), ← Multiset.map_cons, hnat]
  have h8 : ((cGraph ![3, 5]).distLapMatrix ℝ).charpoly.roots.count (8 : ℝ) = 3 := by
    rw [h35_DL_nat, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, multiset_count_natCast]; decide
  have h35_DL : ((cGraph ![3, 5]).distLapMatrix ℝ).charpoly.roots =
      ({0, 8, 8, 8, 13, 13, 13, 13} : Multiset ℝ) := by
    rw [h35_DL_nat]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Nat.cast_zero,
      Nat.cast_ofNat]
  exact ⟨h13, h11, h8, h35_DL⟩

end MultiplicityFormula

/-! ### 2. Number of Distinct Eigenvalues and Sharpness (`thm:distincteig`) -/

section DistinctEigenvalues

/-- **Theorem (`thm:distincteig`, equality part)**: for every connected $\mathcal{C}$-graph
`cGraph α` (`2 ≤ m`, `Even m`, `∀ i, 1 ≤ α i`), `D^L(cGraph α)` and `L(cGraph α)` have the
exact same number of distinct eigenvalues. -/
theorem card_distinctDistLapEigenvalues_eq_lap {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m)
    {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) :
    ((cGraph α).distLapMatrix ℝ).charpoly.roots.toFinset.card =
      ((cGraph α).lapMatrix ℝ).charpoly.roots.toFinset.card := by
  classical
  let n : ℝ := ((∑ i : Fin m, α i : ℕ) : ℝ)
  have hn_pos : (0 : ℝ) < n := by
    have h0 : 0 < ∑ i : Fin m, α i :=
      lt_of_lt_of_le (hα ⟨0, by omega⟩)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin m)))
    exact Nat.cast_pos.mpr h0
  have hDL := roots_charpoly_distLapMatrix_cGraph hm hm_even hα
  have hcnt0 := count_zero_roots_charpoly_lapMatrix_cGraph hm hα
  have h0_mem : (0 : ℝ) ∈ ((cGraph α).lapMatrix ℝ).charpoly.roots.toFinset := by
    rw [Multiset.mem_toFinset]; exact zero_mem_roots_charpoly_lapMatrix_cGraph (by omega) hα
  have h0_not_erase : (0 : ℝ) ∉ (((cGraph α).lapMatrix ℝ).charpoly.roots.erase 0).toFinset := by
    rw [Multiset.mem_toFinset, ← Multiset.count_pos, Multiset.count_erase_self, hcnt0]; decide
  have herase_toFinset :
      (((cGraph α).lapMatrix ℝ).charpoly.roots.erase 0).toFinset =
        ((cGraph α).lapMatrix ℝ).charpoly.roots.toFinset.erase 0 := by
    ext μ
    by_cases hμ0 : μ = 0
    · subst hμ0; simp [h0_not_erase]
    · simp only [Multiset.mem_toFinset, Multiset.mem_erase_of_ne hμ0, Finset.mem_erase, ne_eq,
        hμ0, not_false_eq_true, true_and]
  have h0_not_img :
      (0 : ℝ) ∉
        ((((cGraph α).lapMatrix ℝ).charpoly.roots.erase 0).map (fun μ ↦ 2 * n - μ)).toFinset := by
    rw [Multiset.mem_toFinset, Multiset.mem_map]
    rintro ⟨μ, hμ_erase, hμ_eq⟩
    have hμ_le := (le_card_of_mem_roots_charpoly_lapMatrix_cGraph α
      (Multiset.mem_of_mem_erase hμ_erase)).2
    change μ ≤ n at hμ_le; linarith
  have hinj : Function.Injective (fun μ : ℝ ↦ 2 * n - μ) := fun a b hab ↦ by linarith
  have hL_pos : 1 ≤ ((cGraph α).lapMatrix ℝ).charpoly.roots.toFinset.card :=
    Finset.card_pos.mpr ⟨0, h0_mem⟩
  rw [hDL, Multiset.toFinset_cons, Finset.card_insert_of_notMem h0_not_img,
    Multiset.toFinset_map, Finset.card_image_of_injective _ hinj, herase_toFinset,
    Finset.card_erase_of_mem h0_mem]
  omega

/-- Spectrum-cardinality form of `card_distinctDistLapEigenvalues_eq_lap`. -/
theorem ncard_spectrum_distLapMatrix_cGraph_eq_lap {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m)
    {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) :
    (spectrum ℝ ((cGraph α).distLapMatrix ℝ)).ncard =
      (spectrum ℝ ((cGraph α).lapMatrix ℝ)).ncard := by
  classical
  rw [Matrix.ncard_spectrum_eq_card_toFinset_roots_charpoly,
    Matrix.ncard_spectrum_eq_card_toFinset_roots_charpoly]
  exact card_distinctDistLapEigenvalues_eq_lap hm hm_even hα

/-- **Laplacian distinct-eigenvalue bounds** (`[MMS2024, Thm. 4.1]` proved directly from
`thm:laprecursion`): for every `1 ≤ m` and `∀ i, 1 ≤ α i`,
`m ≤ ((cGraph α).lapMatrix ℝ).charpoly.roots.toFinset.card ≤ 2 * m - 1`. -/
theorem card_distinctLapEigenvalues_bounds {m : ℕ} (hm : 1 ≤ m) {α : Fin m → ℕ}
    (hα : ∀ i, 1 ≤ α i) :
    m ≤ ((cGraph α).lapMatrix ℝ).charpoly.roots.toFinset.card ∧
      ((cGraph α).lapMatrix ℝ).charpoly.roots.toFinset.card ≤ 2 * m - 1 := by
  classical
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      rw [roots_charpoly_lapMatrix_cGraph_one α]
      have hne : α 0 ≠ 0 := by have := hα 0; omega
      simp [Multiset.toFinset_replicate, hne]
    · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
      let α' : Fin k → ℕ := fun i ↦ α i.castSucc
      have hα' : ∀ i : Fin k, 1 ≤ α' i := fun i ↦ hα i.castSucc
      obtain ⟨ih_lo, ih_hi⟩ := ih hk hα'
      let n : ℝ := ((∑ i : Fin (k + 1), α i : ℕ) : ℝ)
      let nk : ℝ := ((∑ i : Fin k, α' i : ℕ) : ℝ)
      have hnk_pos : (0 : ℝ) < nk := by
        have h0 : 0 < ∑ i : Fin k, α' i :=
          lt_of_lt_of_le (hα' ⟨0, hk⟩)
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hk⟩ : Fin k)))
        exact Nat.cast_pos.mpr h0
      have hlast_pos : (0 : ℝ) < (α (Fin.last k) : ℝ) := Nat.cast_pos.mpr (hα (Fin.last k))
      have hn_eq : n = nk + (α (Fin.last k) : ℝ) := by
        dsimp [n, nk, α']; rw [Fin.sum_univ_castSucc, Nat.cast_add]
      have hrec := roots_charpoly_lapMatrix_cGraph_succ hk hα
      let S : Finset ℝ :=
        (((cGraph α').lapMatrix ℝ).charpoly.roots.map (fun θ ↦ n - θ)).toFinset
      let R : Finset ℝ := (Multiset.replicate (α (Fin.last k) - 1) nk).toFinset
      have h0_not_S : (0 : ℝ) ∉ S := by
        rw [Multiset.mem_toFinset, Multiset.mem_map]
        rintro ⟨θ, hθ_mem, hθ_eq⟩
        have hθ_le := (le_card_of_mem_roots_charpoly_lapMatrix_cGraph α' hθ_mem).2
        change θ ≤ nk at hθ_le; linarith
      have h0_not_R : (0 : ℝ) ∉ R := by
        rw [Multiset.mem_toFinset]; intro hmem
        have := Multiset.eq_of_mem_replicate hmem; linarith
      have hinj : Function.Injective (fun θ : ℝ ↦ n - θ) := fun a b hab ↦ by linarith
      have hS_card : S.card = ((cGraph α').lapMatrix ℝ).charpoly.roots.toFinset.card := by
        dsimp [S]; rw [Multiset.toFinset_map, Finset.card_image_of_injective _ hinj]
      have hR_card : R.card ≤ 1 := by
        dsimp [R]; rw [Multiset.toFinset_replicate]; split_ifs <;> simp
      rw [hrec, Multiset.toFinset_cons, Multiset.toFinset_add,
        Finset.card_insert_of_notMem (Finset.notMem_union.mpr ⟨h0_not_S, h0_not_R⟩)]
      have hS_le : S.card ≤ (S ∪ R).card := Finset.card_le_card Finset.subset_union_left
      have hSR_le : (S ∪ R).card ≤ S.card + R.card := Finset.card_union_le S R
      omega

/-- **Theorem (`thm:distincteig`, bounds)**: for every connected $\mathcal{C}$-graph
`cGraph α` (`2 ≤ m`, `Even m`, `∀ i, 1 ≤ α i`),
`m ≤ s(D^L(cGraph α)) ≤ 2 * m - 1`. -/
theorem card_distinctDistLapEigenvalues_bounds {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m)
    {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) :
    m ≤ ((cGraph α).distLapMatrix ℝ).charpoly.roots.toFinset.card ∧
      ((cGraph α).distLapMatrix ℝ).charpoly.roots.toFinset.card ≤ 2 * m - 1 := by
  rw [card_distinctDistLapEigenvalues_eq_lap hm hm_even hα]
  exact card_distinctLapEigenvalues_bounds (by omega) hα

/-- Spectrum-cardinality form of `card_distinctDistLapEigenvalues_bounds`. -/
theorem ncard_spectrum_distLapMatrix_cGraph_bounds {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m)
    {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) :
    m ≤ (spectrum ℝ ((cGraph α).distLapMatrix ℝ)).ncard ∧
      (spectrum ℝ ((cGraph α).distLapMatrix ℝ)).ncard ≤ 2 * m - 1 := by
  classical
  rw [Matrix.ncard_spectrum_eq_card_toFinset_roots_charpoly]
  exact card_distinctDistLapEigenvalues_bounds hm hm_even hα

private lemma card_distinctLapEigenvalues_tail_ones_aux {m : ℕ} (hm : 1 ≤ m) {α : Fin m → ℕ}
    (h0 : 1 ≤ α ⟨0, hm⟩) (htail : ∀ i : Fin m, 0 < i.1 → α i = 1) :
    ((cGraph α).lapMatrix ℝ).charpoly.roots.toFinset.card = m := by
  classical
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      rw [roots_charpoly_lapMatrix_cGraph_one α]
      have hne : α 0 ≠ 0 := by have : α ⟨0, by omega⟩ = α 0 := rfl; omega
      simp [Multiset.toFinset_replicate, hne]
    · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
      let α' : Fin k → ℕ := fun i ↦ α i.castSucc
      have hα_all : ∀ i : Fin (k + 1), 1 ≤ α i := fun i ↦ by
        by_cases hi : i.1 = 0
        · have hi0 : i = ⟨0, Nat.succ_pos k⟩ := Fin.ext (by simp [hi])
          rw [hi0]; exact h0
        · rw [htail i (Nat.pos_of_ne_zero hi)]
      have ih_eq := ih hk h0 fun i hi ↦ htail i.castSucc hi
      have hlast1 : α (Fin.last k) = 1 := htail (Fin.last k) (by simp; omega)
      let n : ℝ := ((∑ i : Fin (k + 1), α i : ℕ) : ℝ)
      let nk : ℝ := ((∑ i : Fin k, α' i : ℕ) : ℝ)
      have hn_gt : nk < n := by
        dsimp [n, nk, α']; rw [Fin.sum_univ_castSucc, Nat.cast_add, hlast1]; norm_num
      have hrec := roots_charpoly_lapMatrix_cGraph_succ hk hα_all
      rw [hlast1, Nat.sub_self, Multiset.replicate_zero, add_zero] at hrec
      have h0_not_in :
          (0 : ℝ) ∉
            (((cGraph α').lapMatrix ℝ).charpoly.roots.map (fun θ ↦ n - θ)).toFinset := by
        rw [Multiset.mem_toFinset, Multiset.mem_map]
        rintro ⟨θ, hθ_mem, hθ_eq⟩
        have hθ_le := (le_card_of_mem_roots_charpoly_lapMatrix_cGraph α' hθ_mem).2
        change θ ≤ nk at hθ_le; linarith
      have hinj : Function.Injective (fun θ : ℝ ↦ n - θ) := fun a b hab ↦ by linarith
      rw [hrec, Multiset.toFinset_cons, Finset.card_insert_of_notMem h0_not_in,
        Multiset.toFinset_map, Finset.card_image_of_injective _ hinj, ih_eq]

/-- **Lower-bound sharpness family (`thm:distincteig` example)**: for `2 ≤ m`, `Even m`, `1 ≤ a`,
and `α 0 = a`, `α i = 1` for `i.1 > 0`, `s(D^L(cGraph α)) = m`. -/
theorem card_distinctDistLapEigenvalues_tail_ones {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m)
    {a : ℕ} (ha : 1 ≤ a) {α : Fin m → ℕ} (h0 : α ⟨0, by omega⟩ = a)
    (htail : ∀ i : Fin m, 0 < i.1 → α i = 1) :
    ((cGraph α).distLapMatrix ℝ).charpoly.roots.toFinset.card = m := by
  have hα0 : 1 ≤ α ⟨0, by omega⟩ := by omega
  have hα : ∀ i : Fin m, 1 ≤ α i := fun i ↦ by
    by_cases hi : i.1 = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by simp [hi])
      rw [hi0]; exact hα0
    · rw [htail i (Nat.pos_of_ne_zero hi)]
  rw [card_distinctDistLapEigenvalues_eq_lap hm hm_even hα]
  exact card_distinctLapEigenvalues_tail_ones_aux (by omega) hα0 htail

/-- Concrete lower-bound witness (`ArXiv.tex:292`): `C(5, 1, 1, 1)` has `s(D^L) = 4 = m`. -/
theorem ex_5_1_1_1_distinct_eq_four :
    ((cGraph ![5, 1, 1, 1]).distLapMatrix ℝ).charpoly.roots.toFinset.card = 4 :=
  card_distinctDistLapEigenvalues_tail_ones (a := 5) (by decide) (by decide) (by decide) rfl
    fun i hi ↦ by fin_cases i <;> simp at hi ⊢

/-- **Exact formula for `m = 2` (`thm:distincteig` example corrected)**: for any `α : Fin 2 → ℕ`
with `1 ≤ α 0` and `1 ≤ α 1`, `s(D^L(cGraph α)) = if α 1 = 1 then 2 else 3`. -/
theorem card_distinctDistLapEigenvalues_two {α : Fin 2 → ℕ} (hα : ∀ i, 1 ≤ α i) :
    ((cGraph α).distLapMatrix ℝ).charpoly.roots.toFinset.card =
      if α 1 = 1 then 2 else 3 := by
  classical
  have hrec := roots_charpoly_lapMatrix_cGraph_succ (k := 1) (by decide) hα
  rw [roots_charpoly_lapMatrix_cGraph_one _, Multiset.map_replicate, sub_zero] at hrec
  have hL :
      ((cGraph α).lapMatrix ℝ).charpoly.roots =
        0 ::ₘ (Multiset.replicate (α 0) ((α 0 : ℝ) + (α 1 : ℝ)) +
          Multiset.replicate (α 1 - 1) (α 0 : ℝ)) := by
    simpa [Fin.sum_univ_two, Fin.sum_univ_one] using hrec
  have ha0 : (0 : ℝ) < (α 0 : ℝ) := Nat.cast_pos.mpr (hα 0)
  have ha1 : (0 : ℝ) < (α 1 : ℝ) := Nat.cast_pos.mpr (hα 1)
  have hne_0 : α 0 ≠ 0 := by have := hα 0; omega
  rw [card_distinctDistLapEigenvalues_eq_lap (by decide) (by decide) hα, hL,
    Multiset.toFinset_cons, Multiset.toFinset_add, Multiset.toFinset_replicate,
    Multiset.toFinset_replicate]
  simp only [hne_0, ↓reduceIte]
  by_cases h11 : α 1 = 1
  · simp only [h11, ↓reduceIte, Nat.sub_self, Finset.union_empty]
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; linarith),
      Finset.card_singleton]
  · have hsub_ne : α 1 - 1 ≠ 0 := by have := hα 1; omega
    simp only [h11, ↓reduceIte, hsub_ne, Finset.union_singleton]
    rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h) <;> linarith),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; linarith),
      Finset.card_singleton]

/-- Concrete witness for `m = 2`, `α₂ ≥ 2`: `C(3, 5)` has `s(D^L) = 3`. -/
theorem ex_3_5_distinct_eq_three :
    ((cGraph ![3, 5]).distLapMatrix ℝ).charpoly.roots.toFinset.card = 3 := by
  simpa using card_distinctDistLapEigenvalues_two ex_3_5_hα

/-- Counterexamples to `ArXiv.tex:292` ("giving $s(D^L(G)) = 3 = 2m - 1$ always"): both `C(1, 1)`
and `C(2, 1)` have `s(D^L) = 2 ≠ 3`. -/
theorem ex_1_1_and_2_1_distinct_eq_two :
    ((cGraph ![1, 1]).distLapMatrix ℝ).charpoly.roots.toFinset.card = 2 ∧
      ((cGraph ![2, 1]).distLapMatrix ℝ).charpoly.roots.toFinset.card = 2 ∧
      ((cGraph ![1, 1]).distLapMatrix ℝ).charpoly.roots.toFinset.card ≠ 3 ∧
      ((cGraph ![2, 1]).distLapMatrix ℝ).charpoly.roots.toFinset.card ≠ 3 := by
  have c11 : ((cGraph ![1, 1]).distLapMatrix ℝ).charpoly.roots.toFinset.card = 2 := by
    rw [card_distinctDistLapEigenvalues_two (fun i ↦ by fin_cases i <;> decide)]; decide
  have c21 : ((cGraph ![2, 1]).distLapMatrix ℝ).charpoly.roots.toFinset.card = 2 := by
    rw [card_distinctDistLapEigenvalues_two (fun i ↦ by fin_cases i <;> decide)]; decide
  exact ⟨c11, c21, by omega, by omega⟩

private lemma card_distinctLapEigenvalues_pow_two_aux (m : ℕ) (hm : 1 ≤ m) :
    ((cGraph (fun i : Fin m ↦ 2 ^ i.1)).lapMatrix ℝ).charpoly.roots.toFinset.card =
      2 * m - 1 := by
  classical
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; rw [roots_charpoly_lapMatrix_cGraph_one _]; simp
    · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
      let α : Fin (k + 1) → ℕ := fun i ↦ 2 ^ i.1
      let α' : Fin k → ℕ := fun i ↦ α i.castSucc
      have hα : ∀ i : Fin (k + 1), 1 ≤ α i := fun i ↦ Nat.one_le_pow _ 2 (by decide)
      have ih_eq : ((cGraph α').lapMatrix ℝ).charpoly.roots.toFinset.card = 2 * k - 1 := ih hk
      have hsum_k : ∑ i : Fin k, α' i = 2 ^ k - 1 := by
        have hgeom : ∀ r : ℕ, (∑ i : Fin r, 2 ^ i.1) + 1 = 2 ^ r := fun r ↦ by
          induction r with
          | zero => simp
          | succ j ihj =>
            rw [Fin.sum_univ_castSucc, Fin.val_last]
            simp only [Fin.val_castSucc]
            rw [pow_succ, ← ihj]; ring
        have hk_geom := hgeom k
        have : ∑ i : Fin k, α' i = ∑ i : Fin k, 2 ^ i.1 := by simp [α', α]
        omega
      let n : ℝ := ((∑ i : Fin (k + 1), α i : ℕ) : ℝ)
      let nk : ℝ := ((∑ i : Fin k, α' i : ℕ) : ℝ)
      have hlast_ge2 : 2 ≤ α (Fin.last k) := by
        change 2 ≤ 2 ^ k; exact Nat.le_self_pow hk0 2
      have hlt_nat : ∑ i : Fin k, α' i < α (Fin.last k) := by
        have hlast_eq : α (Fin.last k) = 2 ^ k := rfl
        have h2k : 2 ≤ 2 ^ k := hlast_ge2
        rw [hsum_k, hlast_eq]; omega
      have hpos_nat : 0 < ∑ i : Fin k, α' i := by
        have h2k : 2 ≤ 2 ^ k := hlast_ge2
        rw [hsum_k]; omega
      have hnk_lt_last : nk < (α (Fin.last k) : ℝ) := by
        dsimp [nk]; exact_mod_cast hlt_nat
      have hnk_pos : (0 : ℝ) < nk := by
        dsimp [nk]; exact_mod_cast hpos_nat
      have hn_eq : n = nk + (α (Fin.last k) : ℝ) := by
        dsimp [n, nk, α']; rw [Fin.sum_univ_castSucc, Nat.cast_add]
      have hrec := roots_charpoly_lapMatrix_cGraph_succ hk hα
      let S : Finset ℝ :=
        (((cGraph α').lapMatrix ℝ).charpoly.roots.map (fun θ ↦ n - θ)).toFinset
      have hsub_ne : α (Fin.last k) - 1 ≠ 0 := by omega
      have htoFinset :
          ((cGraph α).lapMatrix ℝ).charpoly.roots.toFinset = insert (0 : ℝ) (insert nk S) := by
        rw [hrec, Multiset.toFinset_cons, Multiset.toFinset_add, Multiset.toFinset_replicate]
        dsimp [S, n, nk, α']
        simp [hsub_ne]
      have h0_not_S : (0 : ℝ) ∉ S := by
        rw [Multiset.mem_toFinset, Multiset.mem_map]
        rintro ⟨θ, hθ_mem, hθ_eq⟩
        have hθ_le := (le_card_of_mem_roots_charpoly_lapMatrix_cGraph α' hθ_mem).2
        change θ ≤ nk at hθ_le; linarith
      have hnk_not_S : nk ∉ S := by
        rw [Multiset.mem_toFinset, Multiset.mem_map]
        rintro ⟨θ, hθ_mem, hθ_eq⟩
        have hθ_le := (le_card_of_mem_roots_charpoly_lapMatrix_cGraph α' hθ_mem).2
        change θ ≤ nk at hθ_le; linarith
      have hinj : Function.Injective (fun θ : ℝ ↦ n - θ) := fun a b hab ↦ by linarith
      have hS_card : S.card = 2 * k - 1 := by
        dsimp [S]; rw [Multiset.toFinset_map, Finset.card_image_of_injective _ hinj, ih_eq]
      rw [htoFinset, Finset.card_insert_of_notMem (by simp [hnk_pos.ne, h0_not_S]),
        Finset.card_insert_of_notMem hnk_not_S, hS_card]
      omega

/-- **Upper-bound sharpness family (`thm:distincteig`)**: for every `2 ≤ m` (`Even m`),
the geometric creation sequence `α i = 2 ^ i.1` achieves `s(D^L(cGraph α)) = 2 * m - 1`. -/
theorem card_distinctDistLapEigenvalues_pow_two {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m) :
    ((cGraph (fun i : Fin m ↦ 2 ^ i.1)).distLapMatrix ℝ).charpoly.roots.toFinset.card =
      2 * m - 1 := by
  have hα : ∀ i : Fin m, 1 ≤ 2 ^ i.1 := fun i ↦ Nat.one_le_pow _ 2 (by decide)
  rw [card_distinctDistLapEigenvalues_eq_lap hm hm_even hα]
  exact card_distinctLapEigenvalues_pow_two_aux m (by omega)

/-- Concrete upper-bound witness (`ArXiv.tex:292`, `[MMS2024, Remark 4.3]`): `C(5, 2, 3, 4, 2, 8)`
achieves `s(D^L) = 11 = 2 * 6 - 1`. -/
theorem ex_5_2_3_4_2_8_distinct_eq_eleven :
    ((cGraph ![5, 2, 3, 4, 2, 8]).distLapMatrix ℝ).charpoly.roots.toFinset.card = 11 := by
  classical
  let α : Fin 6 → ℕ := ![5, 2, 3, 4, 2, 8]
  have hα : ∀ i : Fin 6, 1 ≤ α i := fun i ↦ by fin_cases i <;> decide
  rw [card_distinctDistLapEigenvalues_eq_lap (by decide) (by decide) hα,
    roots_charpoly_lapMatrix_cGraph_eq_closedForm_nat (by decide) hα,
    Multiset.toFinset_map, Finset.card_image_of_injective _ Nat.cast_injective, Fin.sum_univ_six]
  simp only [propagatedLapEigNat_eq_ite, partialSum_def, Fin.sum_univ_six]
  decide

/-- Distinct Laplacian eigenvalue set of a constant-sequence $\mathcal{C}$-graph `C(p, ..., p)`
(`2 ≤ m`, `2 ≤ p`): `roots.toFinset = (Finset.range (m + 1)).image (fun k ↦ (k * p : ℝ))`. -/
theorem roots_toFinset_lapMatrix_cGraph_const {m p : ℕ} (hm : 2 ≤ m) (hp : 2 ≤ p) :
    ((cGraph (fun _ : Fin m ↦ p)).lapMatrix ℝ).charpoly.roots.toFinset =
      (Finset.range (m + 1)).image (fun k ↦ ((k * p : ℕ) : ℝ)) := by
  classical
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      have hα : ∀ i : Fin 2, 1 ≤ (fun _ : Fin 2 ↦ p) i := fun _ ↦ by dsimp; omega
      have hrec := roots_charpoly_lapMatrix_cGraph_succ (k := 1) (by decide) hα
      rw [roots_charpoly_lapMatrix_cGraph_one _] at hrec
      have hsum2 : ((∑ i : Fin 2, p : ℕ) : ℝ) = ((2 * p : ℕ) : ℝ) := by simp
      have hsum1 : ((∑ i : Fin 1, p : ℕ) : ℝ) = ((1 * p : ℕ) : ℝ) := by simp
      have hp0 : p ≠ 0 := by omega
      have hsub0 : p - 1 ≠ 0 := by omega
      rw [hrec, Multiset.map_replicate, sub_zero, hsum2, hsum1, Multiset.toFinset_cons,
        Multiset.toFinset_add, Multiset.toFinset_replicate, Multiset.toFinset_replicate]
      simp only [hp0, hsub0, ↓reduceIte]
      ext x
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_range]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by omega, by simp⟩
        · exact ⟨2, by omega, by simp⟩
        · exact ⟨1, by omega, by simp⟩
      · rintro ⟨j, hj, rfl⟩
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> simp
    · have hk : 2 ≤ k := by omega
      have ih_eq := ih hk
      have hα : ∀ i : Fin (k + 1), 1 ≤ (fun _ : Fin (k + 1) ↦ p) i := fun _ ↦ by dsimp; omega
      have hrec := roots_charpoly_lapMatrix_cGraph_succ (k := k) (by omega) hα
      have hsum_k1 : ((∑ i : Fin (k + 1), p : ℕ) : ℝ) = (((k + 1) * p : ℕ) : ℝ) := by simp
      have hsum_k : ((∑ i : Fin k, p : ℕ) : ℝ) = ((k * p : ℕ) : ℝ) := by simp
      have hsub0 : p - 1 ≠ 0 := by omega
      rw [hrec, Multiset.toFinset_cons, Multiset.toFinset_add, Multiset.toFinset_map,
        ih_eq, Finset.image_image, hsum_k1, hsum_k, Multiset.toFinset_replicate]
      simp only [hsub0, ↓reduceIte, Finset.union_singleton]
      ext x
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range, Function.comp_apply]
      constructor
      · rintro (rfl | rfl | ⟨j, hj, rfl⟩)
        · exact ⟨0, by omega, by simp⟩
        · exact ⟨k, by omega, rfl⟩
        · refine ⟨k + 1 - j, by omega, ?_⟩
          simp only [Nat.cast_mul, Nat.cast_sub (by omega : j ≤ k + 1), Nat.cast_add, Nat.cast_one]
          ring
      · rintro ⟨j, hj, rfl⟩
        by_cases hj0 : j = 0
        · subst hj0; simp
        · right; right
          refine ⟨k + 1 - j, by omega, ?_⟩
          simp only [Nat.cast_mul, Nat.cast_sub (by omega : j ≤ k + 1), Nat.cast_add, Nat.cast_one]
          ring

/-- **Constant-sequence distinct-eigenvalue theorem (`ArXiv.tex:292`, `[MMS2024, Thm. 4.4]`)**:
for `2 ≤ m` (`Even m`) and `2 ≤ p`, `s(D^L(C(p, ..., p))) = m + 1`. -/
theorem card_distinctDistLapEigenvalues_const {m p : ℕ} (hm : 2 ≤ m) (hm_even : Even m)
    (hp : 2 ≤ p) :
    ((cGraph (fun _ : Fin m ↦ p)).distLapMatrix ℝ).charpoly.roots.toFinset.card = m + 1 := by
  have hα : ∀ i : Fin m, 1 ≤ (fun _ : Fin m ↦ p) i := fun _ ↦ by dsimp; omega
  have hinj : Function.Injective (fun k : ℕ ↦ ((k * p : ℕ) : ℝ)) := fun a b hab ↦
    Nat.mul_right_cancel (by omega) (Nat.cast_injective hab)
  rw [card_distinctDistLapEigenvalues_eq_lap hm hm_even hα,
    roots_toFinset_lapMatrix_cGraph_const hm hp, Finset.card_image_of_injective _ hinj,
    Finset.card_range]

/-- Concrete constant-sequence checks (`ArXiv.tex:292`) for `(p, m) ∈ {(4, 4), (3, 6), (5, 4),
(2, 8)}`. -/
theorem ex_const_distinct_eigenvalues :
    ((cGraph (fun _ : Fin 4 ↦ 4)).distLapMatrix ℝ).charpoly.roots.toFinset.card = 5 ∧
      ((cGraph (fun _ : Fin 6 ↦ 3)).distLapMatrix ℝ).charpoly.roots.toFinset.card = 7 ∧
      ((cGraph (fun _ : Fin 4 ↦ 5)).distLapMatrix ℝ).charpoly.roots.toFinset.card = 5 ∧
      ((cGraph (fun _ : Fin 8 ↦ 2)).distLapMatrix ℝ).charpoly.roots.toFinset.card = 9 :=
  ⟨card_distinctDistLapEigenvalues_const (by decide) (by decide) (by decide),
    card_distinctDistLapEigenvalues_const (by decide) (by decide) (by decide),
    card_distinctDistLapEigenvalues_const (by decide) (by decide) (by decide),
    card_distinctDistLapEigenvalues_const (by decide) (by decide) (by decide)⟩

end DistinctEigenvalues

/-! ### 3. Master Reflection Polynomial Identity and Cospectrality (`thm:polymaster`) -/

section MasterCharpolyAndCospectrality

/-- **Theorem (`thm:polymaster`)**: for every finite connected graph `G` with `G.diam ≤ 2` on
`n = Fintype.card V` vertices, if `(G.lapMatrix ℝ).charpoly = Polynomial.X * ψ`, then:
1. `(G.distLapMatrix ℝ).charpoly = (-1)^(n - 1) • (X * ψ.comp (C (2n) - X))`, and
2. `(C (2n) - X) * (G.distLapMatrix ℝ).charpoly = (-1)^(n - 1) • (X * χ_{L(G)}(C (2n) - X))`. -/
theorem charpoly_distLapMatrix_eq_psi_comp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hdiam : G.diam ≤ 2)
    {ψ : ℝ[X]} (hψ : (G.lapMatrix ℝ).charpoly = Polynomial.X * ψ) :
    let n : ℝ := Fintype.card V
    (G.distLapMatrix ℝ).charpoly =
        ((-1 : ℝ) ^ (Fintype.card V - 1)) •
          (Polynomial.X * ψ.comp (Polynomial.C (2 * n) - Polynomial.X)) ∧
      (Polynomial.C (2 * n) - Polynomial.X) * (G.distLapMatrix ℝ).charpoly =
        ((-1 : ℝ) ^ (Fintype.card V - 1)) •
          (Polynomial.X * (G.lapMatrix ℝ).charpoly.comp (Polynomial.C (2 * n) - Polynomial.X)) := by
  intro n
  have h1 := distLapMatrix_charpoly_eq_reflect hconn hdiam hψ
  refine ⟨h1, ?_⟩
  rw [h1, hψ, Polynomial.mul_comp, Polynomial.X_comp]
  simp only [Polynomial.smul_eq_C_mul]
  ring

/-- Exact monic-quotient `/ₘ` form of `thm:polymaster` dividing `(G.lapMatrix ℝ).charpoly` by
monic `Polynomial.X`. -/
theorem charpoly_distLapMatrix_eq_divByMonic_X {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hdiam : G.diam ≤ 2) :
    let n : ℝ := Fintype.card V
    (G.distLapMatrix ℝ).charpoly =
      ((-1 : ℝ) ^ (Fintype.card V - 1)) •
        (Polynomial.X *
          ((G.lapMatrix ℝ).charpoly /ₘ Polynomial.X).comp
            (Polynomial.C (2 * n) - Polynomial.X)) := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨hT, hfact, _, _⟩ := lapMatrix_charpoly_eq_X_mul_restrict G
  have hdiv : (G.lapMatrix ℝ).charpoly /ₘ Polynomial.X =
      ((G.lapMatrix ℝ).mulVecLin.restrict hT).charpoly := by
    rw [hfact]; exact Polynomial.mul_divByMonic_cancel_left _ Polynomial.monic_X
  rw [hdiv]
  exact (charpoly_distLapMatrix_eq_psi_comp hconn hdiam hfact).1

/-- Exact monic-quotient `/ₘ` form of `thm:polymaster` dividing
`(G.lapMatrix ℝ).charpoly.comp (C (2n) - X)` by monic `Polynomial.X - Polynomial.C (2n)`. -/
theorem charpoly_distLapMatrix_eq_divByMonic_sub {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hdiam : G.diam ≤ 2) :
    let n : ℝ := Fintype.card V
    (G.distLapMatrix ℝ).charpoly =
      ((-1 : ℝ) ^ Fintype.card V) •
        (Polynomial.X *
          ((G.lapMatrix ℝ).charpoly.comp (Polynomial.C (2 * n) - Polynomial.X) /ₘ
            (Polynomial.X - Polynomial.C (2 * n)))) := by
  intro n
  have : Nonempty V := hconn.nonempty
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  obtain ⟨hT, hfact, _, _⟩ := lapMatrix_charpoly_eq_X_mul_restrict G
  let ψ := ((G.lapMatrix ℝ).mulVecLin.restrict hT).charpoly
  have hcomp_eq :
      (G.lapMatrix ℝ).charpoly.comp (Polynomial.C (2 * n) - Polynomial.X) =
        (Polynomial.X - Polynomial.C (2 * n)) *
          (-ψ.comp (Polynomial.C (2 * n) - Polynomial.X)) := by
    rw [hfact, Polynomial.mul_comp, Polynomial.X_comp]; ring
  have hdiv :
      (G.lapMatrix ℝ).charpoly.comp (Polynomial.C (2 * n) - Polynomial.X) /ₘ
          (Polynomial.X - Polynomial.C (2 * n)) =
        -ψ.comp (Polynomial.C (2 * n) - Polynomial.X) := by
    rw [hcomp_eq]; exact Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_sub_C _)
  have hpow : (-1 : ℝ) ^ Fintype.card V = -((-1 : ℝ) ^ (Fintype.card V - 1)) := by
    conv_lhs => rw [show Fintype.card V = (Fintype.card V - 1) + 1 by omega, pow_succ]
    ring
  rw [hdiv, (charpoly_distLapMatrix_eq_psi_comp hconn hdiam hfact).1, hpow]
  simp only [Polynomial.smul_eq_C_mul, map_neg]
  ring

/-- Exact polynomial division `/` form and divisibility statement of `thm:polymaster`. -/
theorem charpoly_distLapMatrix_eq_div {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hdiam : G.diam ≤ 2) :
    let n : ℝ := Fintype.card V
    (Polynomial.C (2 * n) - Polynomial.X) ∣
        (G.lapMatrix ℝ).charpoly.comp (Polynomial.C (2 * n) - Polynomial.X) ∧
      (G.distLapMatrix ℝ).charpoly =
        ((-1 : ℝ) ^ (Fintype.card V - 1)) •
          (Polynomial.X *
            ((G.lapMatrix ℝ).charpoly.comp (Polynomial.C (2 * n) - Polynomial.X) /
              (Polynomial.C (2 * n) - Polynomial.X))) := by
  intro n
  have : Nonempty V := hconn.nonempty
  obtain ⟨_, hfact, _, _⟩ := lapMatrix_charpoly_eq_X_mul_restrict G
  have hne : Polynomial.C (2 * n) - Polynomial.X ≠ 0 := by
    intro h0; have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h0; simp at hcoeff
  have hcomp :
      (G.lapMatrix ℝ).charpoly.comp (Polynomial.C (2 * n) - Polynomial.X) =
        (Polynomial.C (2 * n) - Polynomial.X) *
          (((G.lapMatrix ℝ).charpoly /ₘ Polynomial.X).comp
            (Polynomial.C (2 * n) - Polynomial.X)) := by
    conv_lhs => rw [hfact]
    rw [Polynomial.mul_comp, Polynomial.X_comp, hfact,
      Polynomial.mul_divByMonic_cancel_left _ Polynomial.monic_X]
  refine ⟨⟨_, hcomp⟩, ?_⟩
  rw [charpoly_distLapMatrix_eq_divByMonic_X hconn hdiam, hcomp, mul_div_cancel_left₀ _ hne]

/-- **Diameter-2 cospectrality equivalence (`ArXiv.tex:349–352`)**: two finite connected graphs
`G` and `H` of equal order and diameter at most `2` are `D^L`-cospectral if and only if they are
`L`-cospectral. -/
theorem distLapMatrix_charpoly_eq_iff_lapMatrix_charpoly_eq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hG : G.Connected) (hH : H.Connected)
    (hGd : G.diam ≤ 2) (hHd : H.diam ≤ 2) (hcard : Fintype.card V = Fintype.card W) :
    (G.distLapMatrix ℝ).charpoly = (H.distLapMatrix ℝ).charpoly ↔
      (G.lapMatrix ℝ).charpoly = (H.lapMatrix ℝ).charpoly := by
  have : Nonempty V := hG.nonempty
  have : Nonempty W := hH.nonempty
  obtain ⟨hTG, hfactG, _, _⟩ := lapMatrix_charpoly_eq_X_mul_restrict G
  obtain ⟨hTH, hfactH, _, _⟩ := lapMatrix_charpoly_eq_X_mul_restrict H
  let ψG := ((G.lapMatrix ℝ).mulVecLin.restrict hTG).charpoly
  let ψH := ((H.lapMatrix ℝ).mulVecLin.restrict hTH).charpoly
  let n : ℝ := Fintype.card V
  have hnW : (Fintype.card W : ℝ) = n := by dsimp [n]; exact_mod_cast hcard.symm
  have hLG := (charpoly_distLapMatrix_eq_psi_comp hG hGd hfactG).1
  have hLH := (charpoly_distLapMatrix_eq_psi_comp hH hHd hfactH).1
  rw [hnW, ← hcard] at hLH
  rw [hLG, hLH, hfactG, hfactH]
  have hsign : (-1 : ℝ) ^ (Fintype.card V - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hinv : (Polynomial.C (2 * n) - Polynomial.X).comp (Polynomial.C (2 * n) - Polynomial.X) =
      Polynomial.X := by
    simp only [Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp]; ring
  constructor
  · intro heq
    have heq2 := mul_left_cancel₀ Polynomial.X_ne_zero (smul_right_injective ℝ[X] hsign heq)
    have hcomp := congrArg (fun p : ℝ[X] ↦ p.comp (Polynomial.C (2 * n) - Polynomial.X)) heq2
    rw [Polynomial.comp_assoc, Polynomial.comp_assoc, hinv, Polynomial.comp_X,
      Polynomial.comp_X] at hcomp
    change Polynomial.X * ((G.lapMatrix ℝ).mulVecLin.restrict hTG).charpoly =
      Polynomial.X * ((H.lapMatrix ℝ).mulVecLin.restrict hTH).charpoly
    rw [hcomp]
  · intro heq
    have hψ : ψG = ψH := mul_left_cancel₀ Polynomial.X_ne_zero heq
    change ((-1 : ℝ) ^ (Fintype.card V - 1)) •
        (Polynomial.X * ψG.comp (Polynomial.C (2 * n) - Polynomial.X)) =
      ((-1 : ℝ) ^ (Fintype.card V - 1)) •
        (Polynomial.X * ψH.comp (Polynomial.C (2 * n) - Polynomial.X))
    rw [hψ]

/-- Cograph specialization of `distLapMatrix_charpoly_eq_iff_lapMatrix_charpoly_eq`: connected
cographs of equal order are `D^L`-cospectral iff they are `L`-cospectral. -/
theorem distLapMatrix_charpoly_eq_iff_lapMatrix_charpoly_eq_of_isCograph {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.Connected) (hH : H.Connected) (hGc : G.IsCograph) (hHc : H.IsCograph)
    (hcard : Fintype.card V = Fintype.card W) :
    (G.distLapMatrix ℝ).charpoly = (H.distLapMatrix ℝ).charpoly ↔
      (G.lapMatrix ℝ).charpoly = (H.lapMatrix ℝ).charpoly :=
  distLapMatrix_charpoly_eq_iff_lapMatrix_charpoly_eq hG hH
    (diam_le_two_of_connected_isCograph hG hGc) (diam_le_two_of_connected_isCograph hH hHc) hcard

end MasterCharpolyAndCospectrality

/-! ### 4. Repaired Explicit Characteristic Polynomial (`thm:polyexplicit`) and Counterexamples -/

section ExplicitCharpoly

private lemma multiset_map_finset_sum_poly {ι A B : Type*} (s : Finset ι) (f : A → B)
    (g : ι → Multiset A) :
    (∑ i ∈ s, g i).map f = ∑ i ∈ s, (g i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Multiset.map_add, ih, Finset.sum_insert hi]

private lemma multiset_prod_finset_sum {ι R : Type*} [CommMonoid R] (s : Finset ι)
    (g : ι → Multiset R) :
    (∑ i ∈ s, g i).prod = ∏ i ∈ s, (g i).prod := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Multiset.prod_add, ih, Finset.prod_insert hi]

private lemma natDegree_mul_X_sub_C {p : ℝ[X]} (hp : p.Monic) (a : ℝ) :
    (p * (Polynomial.X - Polynomial.C a)).natDegree = p.natDegree + 1 := by
  rw [hp.natDegree_mul (Polynomial.monic_X_sub_C a), Polynomial.natDegree_X_sub_C]

private lemma natDegree_mul_X_sub_C_pow {p : ℝ[X]} (hp : p.Monic) (a : ℝ) (k : ℕ) :
    (p * (Polynomial.X - Polynomial.C a) ^ k).natDegree = p.natDegree + k := by
  rw [hp.natDegree_mul ((Polynomial.monic_X_sub_C a).pow k),
    (Polynomial.monic_X_sub_C a).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

/-- **Theorem (`thm:polyexplicit`, repaired)**: for every connected $\mathcal{C}$-graph
`cGraph α` (`2 ≤ m`, `Even m`, `∀ i, 1 ≤ α i`) on `n = ∑ i, α i` vertices,
`((cGraph α).distLapMatrix ℝ).charpoly` factors explicitly as:
`X * (X - (2n - λ(1, 0)))^{α₁} * (∏_{2 ≤ b ≤ m-1} (X - (2n - λ(b, 0)))) *`
`  (∏_{2 ≤ b ≤ m} (X - (2n - λ(b, n_{b-1})))^{α_b - 1})`. -/
theorem charpoly_distLapMatrix_cGraph {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m) {α : Fin m → ℕ}
    (hα : ∀ i, 1 ≤ α i) :
    let n : ℝ := ((∑ i : Fin m, α i : ℕ) : ℝ)
    ((cGraph α).distLapMatrix ℝ).charpoly =
      Polynomial.X *
        (Polynomial.X - Polynomial.C (2 * n - propagatedLapEig α ⟨0, by omega⟩ 0)) ^
          (α ⟨0, by omega⟩) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1 ∧ i.1 + 1 < m),
          (Polynomial.X - Polynomial.C (2 * n - propagatedLapEig α i 0))) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1),
          (Polynomial.X - Polynomial.C (2 * n - propagatedLapEig α i (partialSum α i.1))) ^
            (α i - 1)) := by
  classical
  intro n
  have hsplits : ((cGraph α).distLapMatrix ℝ).charpoly.Splits :=
    ((cGraph α).isSymm_distLapMatrix ℝ).splits_charpoly_real
  have hprod := hsplits.eq_prod_roots_of_monic (Matrix.charpoly_monic _)
  let last : Fin m := ⟨m - 1, by omega⟩
  let z0 : Fin m := ⟨0, by omega⟩
  let birth (i : Fin m) : Multiset ℝ :=
    if i.1 = 0 then Multiset.replicate (α i) (propagatedLapEig α i 0)
    else propagatedLapEig α i 0 ::ₘ
      Multiset.replicate (α i - 1) (propagatedLapEig α i (partialSum α i.1))
  let R : Multiset ℝ :=
    (∑ i ∈ Finset.univ.erase last, birth i) +
      Multiset.replicate (α last - 1) (propagatedLapEig α last (partialSum α last.1))
  have hDL : ((cGraph α).distLapMatrix ℝ).charpoly.roots = 0 ::ₘ R.map (fun μ ↦ 2 * n - μ) := by
    rw [roots_charpoly_distLapMatrix_cGraph hm hm_even hα,
      lapMatrix_cGraph_roots_split_last hm hα, Multiset.erase_cons_head]
  have hR_sum :
      R = Multiset.replicate (α z0) (propagatedLapEig α z0 0) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1 ∧ i.1 + 1 < m),
          ({propagatedLapEig α i 0} : Multiset ℝ)) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1),
          Multiset.replicate (α i - 1) (propagatedLapEig α i (partialSum α i.1)) := by
    have hz0_mem : z0 ∈ Finset.univ.erase last := by
      rw [Finset.mem_erase]; refine ⟨fun h ↦ ?_, Finset.mem_univ _⟩
      have := congrArg Fin.val h; simp [z0, last] at this; omega
    have hmid_eq : (Finset.univ.erase last).erase z0 =
        Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1 ∧ i.1 + 1 < m) := by
      ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
      constructor
      · rintro ⟨hi0, hil⟩
        have h1 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        have h2 : i.1 ≠ m - 1 := fun h ↦ hil (Fin.ext h)
        have := i.isLt; omega
      · rintro ⟨h1, h2⟩
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have := congrArg Fin.val h; simp [z0] at this; omega
        · have := congrArg Fin.val h; simp [last] at this; omega
    have hge1_eq : insert last (Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1 ∧ i.1 + 1 < m)) =
        Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1) := by
      ext i; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨h1, _⟩)
        · simp [last]; omega
        · exact h1
      · intro h1
        by_cases hlt : i.1 + 1 < m
        · exact Or.inr ⟨h1, hlt⟩
        · left; exact Fin.ext (by have := i.isLt; simp [last]; omega)
    have hlast_not_mid :
        last ∉ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1 ∧ i.1 + 1 < m) := by
      simp [last]; omega
    dsimp [R]
    rw [← Finset.add_sum_erase (Finset.univ.erase last) birth hz0_mem,
      show birth z0 = Multiset.replicate (α z0) (propagatedLapEig α z0 0) by simp [birth, z0],
      hmid_eq]
    have hmid_split :
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1 ∧ i.1 + 1 < m), birth i =
          (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1 ∧ i.1 + 1 < m),
            ({propagatedLapEig α i 0} : Multiset ℝ)) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1 ∧ i.1 + 1 < m),
            Multiset.replicate (α i - 1) (propagatedLapEig α i (partialSum α i.1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : i.1 ≠ 0 := by have := (Finset.mem_filter.mp hi).2.1; omega
      simp [birth, hi1, Multiset.singleton_add]
    rw [hmid_split, ← hge1_eq, Finset.sum_insert hlast_not_mid]
    abel
  rw [hprod, hDL, hR_sum, Multiset.map_cons, Multiset.prod_cons, map_zero, sub_zero,
    Multiset.map_map, Multiset.map_add, Multiset.map_add, Multiset.map_replicate,
    multiset_map_finset_sum_poly, multiset_map_finset_sum_poly,
    Multiset.prod_add, Multiset.prod_add, Multiset.prod_replicate,
    multiset_prod_finset_sum, multiset_prod_finset_sum, ← mul_assoc, ← mul_assoc]
  congr 1
  · congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Multiset.map_replicate, Multiset.prod_replicate]; rfl

/-- **Example (`ArXiv.tex:330–341`)**: for `G = C(4, 3, 2, 2)` (`n = 11`), the characteristic
polynomial of `D^L(G)` equals both the factored form
`X * (X - 11) * (X - 13)^5 * (X - 16)^2 * (X - 18) * (X - 20)` and the degree-11 expanded
polynomial. -/
theorem ex_4_3_2_2_distLap_charpoly_expanded :
    ((cGraph ![4, 3, 2, 2]).distLapMatrix ℝ).charpoly =
        Polynomial.X * (Polynomial.X - Polynomial.C 11) * (Polynomial.X - Polynomial.C 13) ^ 5 *
          (Polynomial.X - Polynomial.C 16) ^ 2 * (Polynomial.X - Polynomial.C 18) *
          (Polynomial.X - Polynomial.C 20) ∧
      ((cGraph ![4, 3, 2, 2]).distLapMatrix ℝ).charpoly =
        Polynomial.X ^ 11 - Polynomial.C 146 * Polynomial.X ^ 10 +
          Polynomial.C 9557 * Polynomial.X ^ 9 - Polynomial.C 369390 * Polynomial.X ^ 8 +
          Polynomial.C 9336643 * Polynomial.X ^ 7 - Polynomial.C 161266918 * Polynomial.X ^ 6 +
          Polynomial.C 1927856463 * Polynomial.X ^ 5 - Polynomial.C 15751245146 * Polynomial.X ^ 4 +
          Polynomial.C 84182273240 * Polynomial.X ^ 3 -
          Polynomial.C 265769929984 * Polynomial.X ^ 2 +
          Polynomial.C 376401991680 * Polynomial.X := by
  have hsplits : ((cGraph ![4, 3, 2, 2]).distLapMatrix ℝ).charpoly.Splits :=
    ((cGraph ![4, 3, 2, 2]).isSymm_distLapMatrix ℝ).splits_charpoly_real
  have hfac : ((cGraph ![4, 3, 2, 2]).distLapMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C 11) * (Polynomial.X - Polynomial.C 13) ^ 5 *
        (Polynomial.X - Polynomial.C 16) ^ 2 * (Polynomial.X - Polynomial.C 18) *
        (Polynomial.X - Polynomial.C 20) := by
    rw [hsplits.eq_prod_roots_of_monic (Matrix.charpoly_monic _), ex_4_3_2_2_distLap_roots]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, map_zero, sub_zero]
    ring
  refine ⟨hfac, ?_⟩
  rw [hfac]
  simp only [map_ofNat]
  ring

/-- Literal printed RHS of `thm:polyexplicit` in `ArXiv.tex:322`:
`x · ∏_{b=2}^m (x - (2n - λ(b, 0))) · ∏_{b=2}^m (x - (2n - λ(b, n_{b-1})))^{α_b - 1}`. -/
@[expose]
noncomputable def printedDistLapPolyFormula {m : ℕ} (α : Fin m → ℕ) : ℝ[X] :=
  let n : ℝ := ((∑ i : Fin m, α i : ℕ) : ℝ)
  Polynomial.X *
    (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1),
      (Polynomial.X - Polynomial.C (2 * n - propagatedLapEig α i 0))) *
    (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1),
      (Polynomial.X - Polynomial.C (2 * n - propagatedLapEig α i (partialSum α i.1))) ^ (α i - 1))

/-- Definitional unfolding of `printedDistLapPolyFormula`. -/
theorem printedDistLapPolyFormula_def {m : ℕ} (α : Fin m → ℕ) :
    printedDistLapPolyFormula α =
      let n : ℝ := ((∑ i : Fin m, α i : ℕ) : ℝ)
      Polynomial.X *
        (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1),
          (Polynomial.X - Polynomial.C (2 * n - propagatedLapEig α i 0))) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1),
          (Polynomial.X - Polynomial.C (2 * n - propagatedLapEig α i (partialSum α i.1))) ^
            (α i - 1)) :=
  rfl

private lemma fin4_filter_ge1 :
    Finset.univ.filter (fun i : Fin 4 ↦ 1 ≤ i.1) = ({1, 2, 3} : Finset (Fin 4)) := by decide

private lemma fin4_filter_mid :
    Finset.univ.filter (fun i : Fin 4 ↦ 1 ≤ i.1 ∧ i.1 + 1 < 4) =
      ({1, 2} : Finset (Fin 4)) := by decide

/-- Counterexample on `C(4, 3, 2, 2)` showing the literal printed formula of `ArXiv.tex:322`
disagrees with `((cGraph ![4, 3, 2, 2]).distLapMatrix ℝ).charpoly`: it has `natDegree = 8 ≠ 11`
and vanishes at `22` while `charpoly.eval 22 ≠ 0`. -/
theorem printedDistLapPolyFormula_ne_charpoly_4_3_2_2 :
    printedDistLapPolyFormula ![4, 3, 2, 2] ≠
        ((cGraph ![4, 3, 2, 2]).distLapMatrix ℝ).charpoly ∧
      (printedDistLapPolyFormula ![4, 3, 2, 2]).natDegree = 8 ∧
      ((cGraph ![4, 3, 2, 2]).distLapMatrix ℝ).charpoly.natDegree = 11 ∧
      (printedDistLapPolyFormula ![4, 3, 2, 2]).eval 22 = 0 ∧
      ((cGraph ![4, 3, 2, 2]).distLapMatrix ℝ).charpoly.eval 22 ≠ 0 := by
  let α : Fin 4 → ℕ := ![4, 3, 2, 2]
  have hsum : ((∑ i : Fin 4, α i : ℕ) : ℝ) = 11 := by simp [α, Fin.sum_univ_four]
  have h10 : propagatedLapEig α 1 0 = 2 := by
    rw [propagatedLapEig_zero_eq_coe]; norm_cast
  have h20 : propagatedLapEig α 2 0 = 11 := by
    rw [propagatedLapEig_zero_eq_coe]; norm_cast
  have h30 : propagatedLapEig α 3 0 = 0 := by
    rw [propagatedLapEig_zero_eq_coe]; norm_cast
  have h11 : propagatedLapEig α 1 (partialSum α (1 : Fin 4).1) = 6 := by
    rw [propagatedLapEig_eq_coe α 1 le_rfl]; norm_cast
  have h21 : propagatedLapEig α 2 (partialSum α (2 : Fin 4).1) = 4 := by
    rw [propagatedLapEig_eq_coe α 2 le_rfl]; norm_cast
  have h31 : propagatedLapEig α 3 (partialSum α (3 : Fin 4).1) = 9 := by
    rw [propagatedLapEig_eq_coe α 3 le_rfl]; norm_cast
  have hprinted :
      printedDistLapPolyFormula α =
        Polynomial.X * (Polynomial.X - Polynomial.C 20) * (Polynomial.X - Polynomial.C 11) *
          (Polynomial.X - Polynomial.C 22) * (Polynomial.X - Polynomial.C 16) ^ 2 *
          (Polynomial.X - Polynomial.C 18) * (Polynomial.X - Polynomial.C 13) := by
    rw [printedDistLapPolyFormula_def]; dsimp only; rw [hsum, fin4_filter_ge1]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      h10, h20, h30, h11, h21, h31]
    rw [show α 1 - 1 = 2 from rfl, show α 2 - 1 = 1 from rfl, show α 3 - 1 = 1 from rfl]
    norm_num; ring
  have hdeg_char : ((cGraph α).distLapMatrix ℝ).charpoly.natDegree = 11 := by
    rw [Matrix.charpoly_natDegree_eq_dim, card_cGraph]; simp [α, Fin.sum_univ_four]
  have heval_printed : (printedDistLapPolyFormula α).eval 22 = 0 := by rw [hprinted]; simp
  have heval_char : ((cGraph α).distLapMatrix ℝ).charpoly.eval 22 ≠ 0 := by
    rw [ex_4_3_2_2_distLap_charpoly_expanded.1]; norm_num
  have hdeg_printed : (printedDistLapPolyFormula α).natDegree = 8 := by
    rw [hprinted]
    have m1 := Polynomial.monic_X.mul (Polynomial.monic_X_sub_C (20 : ℝ))
    have m2 := m1.mul (Polynomial.monic_X_sub_C (11 : ℝ))
    have m3 := m2.mul (Polynomial.monic_X_sub_C (22 : ℝ))
    have m4 := m3.mul ((Polynomial.monic_X_sub_C (16 : ℝ)).pow 2)
    have m5 := m4.mul (Polynomial.monic_X_sub_C (18 : ℝ))
    rw [natDegree_mul_X_sub_C m5, natDegree_mul_X_sub_C m4, natDegree_mul_X_sub_C_pow m3,
      natDegree_mul_X_sub_C m2, natDegree_mul_X_sub_C m1,
      natDegree_mul_X_sub_C Polynomial.monic_X, Polynomial.natDegree_X]
  exact ⟨fun heq ↦ heval_char (heq ▸ heval_printed),
    hdeg_printed, hdeg_char, heval_printed, heval_char⟩

/-- Counterexample on `C(1, 3, 1, 2)` showing that even when `α₁ = 1` (so the degrees match,
`natDegree = 7 = 7`), the literal printed formula of `ArXiv.tex:322` still differs from
`((cGraph ![1, 3, 1, 2]).distLapMatrix ℝ).charpoly`: it vanishes at `14 = 2n` while
`charpoly.eval 14 ≠ 0`. -/
theorem printedDistLapPolyFormula_ne_charpoly_1_3_1_2 :
    printedDistLapPolyFormula ![1, 3, 1, 2] ≠
        ((cGraph ![1, 3, 1, 2]).distLapMatrix ℝ).charpoly ∧
      (printedDistLapPolyFormula ![1, 3, 1, 2]).natDegree = 7 ∧
      ((cGraph ![1, 3, 1, 2]).distLapMatrix ℝ).charpoly.natDegree = 7 ∧
      (printedDistLapPolyFormula ![1, 3, 1, 2]).eval 14 = 0 ∧
      ((cGraph ![1, 3, 1, 2]).distLapMatrix ℝ).charpoly.eval 14 ≠ 0 := by
  let α : Fin 4 → ℕ := ![1, 3, 1, 2]
  have hα : ∀ i : Fin 4, 1 ≤ α i := fun i ↦ by fin_cases i <;> decide
  have hsum : ((∑ i : Fin 4, α i : ℕ) : ℝ) = 7 := by simp [α, Fin.sum_univ_four]
  have h00 : propagatedLapEig α ⟨0, by decide⟩ 0 = 6 := by
    rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, propagatedLapEig_zero_eq_coe]; norm_cast
  have h10 : propagatedLapEig α 1 0 = 2 := by
    rw [propagatedLapEig_zero_eq_coe]; norm_cast
  have h20 : propagatedLapEig α 2 0 = 7 := by
    rw [propagatedLapEig_zero_eq_coe]; norm_cast
  have h30 : propagatedLapEig α 3 0 = 0 := by
    rw [propagatedLapEig_zero_eq_coe]; norm_cast
  have h11 : propagatedLapEig α 1 (partialSum α (1 : Fin 4).1) = 3 := by
    rw [propagatedLapEig_eq_coe α 1 le_rfl]; norm_cast
  have h21 : propagatedLapEig α 2 (partialSum α (2 : Fin 4).1) = 3 := by
    rw [propagatedLapEig_eq_coe α 2 le_rfl]; norm_cast
  have h31 : propagatedLapEig α 3 (partialSum α (3 : Fin 4).1) = 5 := by
    rw [propagatedLapEig_eq_coe α 3 le_rfl]; norm_cast
  have hprinted :
      printedDistLapPolyFormula α =
        Polynomial.X * (Polynomial.X - Polynomial.C 12) * (Polynomial.X - Polynomial.C 7) *
          (Polynomial.X - Polynomial.C 14) * (Polynomial.X - Polynomial.C 11) ^ 2 *
          (Polynomial.X - Polynomial.C 9) := by
    rw [printedDistLapPolyFormula_def]; dsimp only; rw [hsum, fin4_filter_ge1]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      h10, h20, h30, h11, h21, h31]
    rw [show α 1 - 1 = 2 from rfl, show α 2 - 1 = 0 from rfl, show α 3 - 1 = 1 from rfl]
    norm_num; ring
  have hchar :
      ((cGraph α).distLapMatrix ℝ).charpoly =
        Polynomial.X * (Polynomial.X - Polynomial.C 8) * (Polynomial.X - Polynomial.C 12) *
          (Polynomial.X - Polynomial.C 7) * (Polynomial.X - Polynomial.C 11) ^ 2 *
          (Polynomial.X - Polynomial.C 9) := by
    have h := charpoly_distLapMatrix_cGraph (by decide) (by decide) hα
    dsimp only at h
    rw [h, hsum, fin4_filter_mid, fin4_filter_ge1]
    rw [Finset.prod_insert (by decide), Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      h00, h10, h20, h11, h21, h31]
    rw [show α ⟨0, by decide⟩ = 1 from rfl, show α 1 - 1 = 2 from rfl,
      show α 2 - 1 = 0 from rfl, show α 3 - 1 = 1 from rfl]
    norm_num; ring
  have hdeg_char : ((cGraph α).distLapMatrix ℝ).charpoly.natDegree = 7 := by
    rw [Matrix.charpoly_natDegree_eq_dim, card_cGraph]; simp [α, Fin.sum_univ_four]
  have heval_printed : (printedDistLapPolyFormula α).eval 14 = 0 := by rw [hprinted]; simp
  have heval_char : ((cGraph α).distLapMatrix ℝ).charpoly.eval 14 ≠ 0 := by rw [hchar]; norm_num
  have hdeg_printed : (printedDistLapPolyFormula α).natDegree = 7 := by
    rw [hprinted]
    have m1 := Polynomial.monic_X.mul (Polynomial.monic_X_sub_C (12 : ℝ))
    have m2 := m1.mul (Polynomial.monic_X_sub_C (7 : ℝ))
    have m3 := m2.mul (Polynomial.monic_X_sub_C (14 : ℝ))
    have m4 := m3.mul ((Polynomial.monic_X_sub_C (11 : ℝ)).pow 2)
    rw [natDegree_mul_X_sub_C m4, natDegree_mul_X_sub_C_pow m3, natDegree_mul_X_sub_C m2,
      natDegree_mul_X_sub_C m1, natDegree_mul_X_sub_C Polynomial.monic_X, Polynomial.natDegree_X]
  exact ⟨fun heq ↦ heval_char (heq ▸ heval_printed),
    hdeg_printed, hdeg_char, heval_printed, heval_char⟩

end ExplicitCharpoly

end Papers.arxiv_2610_08599
