module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Boolean degree one functions
   on the Grassmann scheme", arXiv:2606.23465, https://arxiv.org/abs/2606.23465. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.JohnsonSpace
public import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Boolean Degree One Functions on the Johnson Scheme

This module formalizes Appendix A of Yuval Filmus,
*Boolean degree one functions on the Grassmann scheme* (`arXiv:2606.23465v2`), establishing that
every Boolean degree one function on the Johnson scheme $J(n, k)$ is trivial (`0`, `1`,
$x_i$, or $1 - x_i$) whenever $\min(k, n - k) \ge 2$:

1. **Definitions and duality**: `JohnsonScheme`, `johnsonCoord`, `IsJohnsonBoolean`,
   `IsJohnsonDegreeOne`, `IsJohnsonTrivial`, `IsJohnsonDOT`, the equivalence
   `isJohnsonDegreeOne_iff_mem_inclSubspace_one` with `Johnson.inclSubspace`, and complement
   duality `johnson_dot_duality`.
2. **Direct proof of Theorem A.1 (`johnson_dot_of_two_le_min`)**: swaps of one
   and two elements show that shifted coefficients $\delta_i = c_i - \min_j c_j$ take values in
   $\{0, 1\}$ with either at most one `1` or at most one `0`.
3. **Restriction step Proposition A.2 (`johnson_dot_step`)**: for $n \ge k + 2$,
   restrictions to $n$-subsets and $(n - 1)$-subsets together with connectivity of
   `johnsonGraph` propagate sign and support across $J(n', n)$ and its stars $G_{i_0}$; the
   boundary case $n = k + 1 < n'$ is discharged directly via `johnson_dot_of_two_le_min`.
4. **Alternative deduction from $J(4, 2)$**: direct classification `johnson_dot_four_two` on
   $J(4, 2)$, two-parameter induction `johnson_dot_step_both`, and the inductive proof
   `johnson_dot_of_two_le_min_via_step` of Theorem A.1.

## Main declarations

- `Papers.arxiv_2606_23465.JohnsonScheme`, `Papers.arxiv_2606_23465.johnsonCoord`,
  `Papers.arxiv_2606_23465.IsJohnsonBoolean`, `Papers.arxiv_2606_23465.IsJohnsonDegreeOne`,
  `Papers.arxiv_2606_23465.IsJohnsonTrivial`, `Papers.arxiv_2606_23465.IsJohnsonDOT`
- `Papers.arxiv_2606_23465.isJohnsonDegreeOne_iff_mem_inclSubspace_one`,
  `Papers.arxiv_2606_23465.johnson_dot_duality`
- `Papers.arxiv_2606_23465.johnson_dot_of_two_le_min`
- `Papers.arxiv_2606_23465.johnsonGraph`, `Papers.arxiv_2606_23465.johnsonGraph_adj`,
  `Papers.arxiv_2606_23465.johnsonGraph_connected`
- `Papers.arxiv_2606_23465.johnson_dot_step_of_add_two_le`,
  `Papers.arxiv_2606_23465.johnson_dot_step`
- `Papers.arxiv_2606_23465.johnson_dot_four_two`,
  `Papers.arxiv_2606_23465.johnson_dot_step_both`,
  `Papers.arxiv_2606_23465.johnson_dot_of_two_le_min_via_step`

## Source correspondence

From `exposition.tex`, Appendix A:

- Definitions of $J(n, k)$, $x_i$, Boolean degree one functions, trivial functions, and DOT:
  `JohnsonScheme`, `johnsonCoord`, `IsJohnsonBoolean`, `IsJohnsonDegreeOne`, `IsJohnsonTrivial`,
  `IsJohnsonDOT`.
- Theorem A.1 (`exposition.tex:577-579`): `johnson_dot_of_two_le_min` (direct proof) and
  `johnson_dot_of_two_le_min_via_step` (deduction from `johnson_dot_four_two`,
  `johnson_dot_step`, and `johnson_dot_duality`).
- Proposition A.2 (`exposition.tex:596-598`): `johnson_dot_step` (via
  `johnson_dot_step_of_add_two_le` using `johnsonGraph` and `johnsonGraph_connected` for
  $k + 2 \le n$, and `johnson_dot_of_two_le_min` when $n = k + 1 < n'$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23465

open Finset

/-! ### 1. Definitions, Basic API, and Duality -/

/-- The Johnson scheme `J(n, k)` of `k`-element subsets of `Fin n`. -/
@[nolint defsWithUnderscore]
abbrev JohnsonScheme (n k : ℕ) := Johnson.Slice (Fin n) k

/-- The coordinate indicator `x_i` on `JohnsonScheme n k`: `1` if `i ∈ S` and `0` otherwise. -/
@[expose, nolint defsWithUnderscore]
noncomputable def johnsonCoord {n k : ℕ} (i : Fin n) (S : JohnsonScheme n k) : ℝ :=
  if i ∈ S.1 then 1 else 0

/-- Definitional unfolding of `johnsonCoord`. -/
theorem johnsonCoord_def {n k : ℕ} (i : Fin n) (S : JohnsonScheme n k) :
    johnsonCoord i S = if i ∈ S.1 then 1 else 0 := rfl

@[simp]
theorem johnsonCoord_of_mem {n k : ℕ} {i : Fin n} {S : JohnsonScheme n k} (hi : i ∈ S.1) :
    johnsonCoord i S = 1 := by
  simp [johnsonCoord_def, hi]

@[simp]
theorem johnsonCoord_of_notMem {n k : ℕ} {i : Fin n} {S : JohnsonScheme n k} (hi : i ∉ S.1) :
    johnsonCoord i S = 0 := by
  simp [johnsonCoord_def, hi]

theorem johnsonCoord_eq_zero_or_one {n k : ℕ} (i : Fin n) (S : JohnsonScheme n k) :
    johnsonCoord i S = 0 ∨ johnsonCoord i S = 1 := by
  by_cases hi : i ∈ S.1 <;> simp [hi]

/-- Sum of all coordinate indicators `x_i` over `i : Fin n` equals `k` on `JohnsonScheme n k`. -/
theorem sum_johnsonCoord {n k : ℕ} (S : JohnsonScheme n k) :
    ∑ i : Fin n, johnsonCoord i S = (k : ℝ) := by
  have hsum : ∑ i : Fin n, johnsonCoord i S = ∑ i ∈ S.1, (1 : ℝ) := by
    simp only [johnsonCoord_def]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, S.2]

private lemma sum_mul_johnsonCoord {n k : ℕ} (c : Fin n → ℝ) (S : JohnsonScheme n k) :
    ∑ i : Fin n, c i * johnsonCoord i S = ∑ i ∈ S.1, c i := by
  have hterm : ∀ i : Fin n, c i * johnsonCoord i S = if i ∈ S.1 then c i else 0 := fun i ↦ by
    by_cases hi : i ∈ S.1 <;> simp [hi]
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- A real-valued function on `JohnsonScheme n k` is Boolean if all its values lie in `{0, 1}`. -/
@[nolint defsWithUnderscore]
def IsJohnsonBoolean {n k : ℕ} (f : JohnsonScheme n k → ℝ) : Prop :=
  ∀ S, f S = 0 ∨ f S = 1

theorem isJohnsonBoolean_def {n k : ℕ} (f : JohnsonScheme n k → ℝ) :
    IsJohnsonBoolean f ↔ ∀ S, f S = 0 ∨ f S = 1 := Iff.rfl

theorem isJohnsonBoolean_one_sub {n k : ℕ} {f : JohnsonScheme n k → ℝ}
    (hf : IsJohnsonBoolean f) : IsJohnsonBoolean (fun S ↦ 1 - f S) := fun S ↦ by
  rcases hf S with h0 | h1
  · right; simp [h0]
  · left; simp [h1]

/-- A function on `JohnsonScheme n k` has degree one if it is a linear combination of `x_i`. -/
@[nolint defsWithUnderscore]
def IsJohnsonDegreeOne {n k : ℕ} (f : JohnsonScheme n k → ℝ) : Prop :=
  ∃ c : Fin n → ℝ, ∀ S, f S = ∑ i : Fin n, c i * johnsonCoord i S

theorem isJohnsonDegreeOne_def {n k : ℕ} (f : JohnsonScheme n k → ℝ) :
    IsJohnsonDegreeOne f ↔ ∃ c : Fin n → ℝ, ∀ S, f S = ∑ i : Fin n, c i * johnsonCoord i S :=
  Iff.rfl

/-- Degree-one functions on `JohnsonScheme n k` coincide with `Johnson.inclSubspace (Fin n) k 1`.
-/
theorem isJohnsonDegreeOne_iff_mem_inclSubspace_one {n k : ℕ} (f : JohnsonScheme n k → ℝ) :
    IsJohnsonDegreeOne f ↔ WithLp.toLp 2 f ∈ Johnson.inclSubspace (Fin n) k 1 := by
  rw [isJohnsonDegreeOne_def, Johnson.mem_inclSubspace_one_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, fun S ↦ by simpa [sum_mul_johnsonCoord] using hc S⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, fun S ↦ by simpa [sum_mul_johnsonCoord] using hc S⟩

theorem isJohnsonDegreeOne_one_sub {n k : ℕ} (hk : 1 ≤ k) {f : JohnsonScheme n k → ℝ}
    (hf : IsJohnsonDegreeOne f) : IsJohnsonDegreeOne (fun S ↦ 1 - f S) := by
  rcases hf with ⟨c, hc⟩
  refine ⟨fun i ↦ (1 : ℝ) / k - c i, fun S ↦ ?_⟩
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  calc
    1 - f S = (k : ℝ)⁻¹ * (k : ℝ) - ∑ i : Fin n, c i * johnsonCoord i S := by
      rw [inv_mul_cancel₀ hk0, hc S]
    _ = ∑ i : Fin n, ((1 : ℝ) / k) * johnsonCoord i S - ∑ i : Fin n, c i * johnsonCoord i S := by
      rw [← Finset.mul_sum, sum_johnsonCoord, one_div]
    _ = ∑ i : Fin n, ((1 : ℝ) / k - c i) * johnsonCoord i S := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- A function on `JohnsonScheme n k` is trivial if it is `0`, `1`, `x_i`, or `1 - x_i`. -/
@[nolint defsWithUnderscore]
def IsJohnsonTrivial {n k : ℕ} (f : JohnsonScheme n k → ℝ) : Prop :=
  f = 0 ∨ f = (fun _ ↦ 1) ∨ (∃ i : Fin n, f = johnsonCoord i) ∨
    (∃ i : Fin n, f = fun S ↦ 1 - johnsonCoord i S)

theorem isJohnsonTrivial_def {n k : ℕ} (f : JohnsonScheme n k → ℝ) :
    IsJohnsonTrivial f ↔
      f = 0 ∨ f = (fun _ ↦ 1) ∨ (∃ i : Fin n, f = johnsonCoord i) ∨
        (∃ i : Fin n, f = fun S ↦ 1 - johnsonCoord i S) := Iff.rfl

theorem isJohnsonTrivial_one_sub_iff {n k : ℕ} (f : JohnsonScheme n k → ℝ) :
    IsJohnsonTrivial (fun S ↦ 1 - f S) ↔ IsJohnsonTrivial f := by
  have hcomp : ∀ g : JohnsonScheme n k → ℝ,
      (fun S ↦ 1 - g S) = 0 ↔ g = (fun _ ↦ 1) := fun g ↦ by
    constructor <;> intro h <;> funext S
    · have hS := congrFun h S; simp only [Pi.zero_apply] at hS; linarith
    · have hS := congrFun h S; simp only [Pi.zero_apply]; linarith
  have hcomp1 : ∀ g : JohnsonScheme n k → ℝ,
      (fun S ↦ 1 - g S) = (fun _ ↦ 1) ↔ g = 0 := fun g ↦ by
    constructor <;> intro h <;> funext S
    · have hS := congrFun h S; simp only [Pi.zero_apply]; linarith
    · have hS := congrFun h S; simp only [Pi.zero_apply] at hS; linarith
  have hcompi : ∀ (g : JohnsonScheme n k → ℝ) (i : Fin n),
      (fun S ↦ 1 - g S) = johnsonCoord i ↔ g = fun S ↦ 1 - johnsonCoord i S := fun g i ↦ by
    constructor <;> intro h <;> funext S
    · have hS := congrFun h S; linarith
    · have hS := congrFun h S; linarith
  have hcomp1i : ∀ (g : JohnsonScheme n k → ℝ) (i : Fin n),
      (fun S ↦ 1 - g S) = (fun S ↦ 1 - johnsonCoord i S) ↔ g = johnsonCoord i := fun g i ↦ by
    constructor <;> intro h <;> funext S
    · have hS := congrFun h S; linarith
    · have hS := congrFun h S; linarith
  simp only [isJohnsonTrivial_def, hcomp, hcomp1, hcompi, hcomp1i]
  tauto

/-- `J(n, k)` is degree-one trivial (DOT) if every Boolean degree-one function on it is trivial.
-/
@[nolint defsWithUnderscore]
def IsJohnsonDOT (n k : ℕ) : Prop :=
  ∀ f : JohnsonScheme n k → ℝ, IsJohnsonBoolean f → IsJohnsonDegreeOne f → IsJohnsonTrivial f

theorem isJohnsonDOT_def (n k : ℕ) :
    IsJohnsonDOT n k ↔
      ∀ f : JohnsonScheme n k → ℝ, IsJohnsonBoolean f → IsJohnsonDegreeOne f → IsJohnsonTrivial f :=
  Iff.rfl

/-- Duality for the degree-one triviality property: if `J(n, k)` is DOT and `k ≤ n`, then
`J(n, n - k)` is also DOT. -/
theorem johnson_dot_duality {n k : ℕ} (hkn : k ≤ n) (hdot : IsJohnsonDOT n k) :
    IsJohnsonDOT n (n - k) := by
  intro f hfB hfD
  by_cases hk0 : k = 0
  · subst hk0
    have hsub : ∀ S T : JohnsonScheme n (n - 0), S = T := fun S T ↦ by
      apply Subtype.ext
      have hS : S.1 = Finset.univ := Finset.eq_univ_of_card S.1 (by simpa using S.2)
      have hT : T.1 = Finset.univ := Finset.eq_univ_of_card T.1 (by simpa using T.2)
      exact hS.trans hT.symm
    let S₀ : JohnsonScheme n (n - 0) := ⟨Finset.univ, by simp⟩
    rcases hfB S₀ with h0 | h1
    · left; funext S; rw [hsub S S₀, h0]; rfl
    · right; left; funext S; rw [hsub S S₀, h1]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    rcases hfD with ⟨c, hc⟩
    let complS : JohnsonScheme n k → JohnsonScheme n (n - k) := fun S ↦
      ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]⟩
    let uncomplS : JohnsonScheme n (n - k) → JohnsonScheme n k := fun T ↦
      ⟨T.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, T.2]; omega⟩
    let fDual : JohnsonScheme n k → ℝ := fun S ↦ f (complS S)
    have hfDualB : IsJohnsonBoolean fDual := fun S ↦ hfB (complS S)
    have hfDualD : IsJohnsonDegreeOne fDual := by
      let C : ℝ := ∑ i : Fin n, c i
      refine ⟨fun i ↦ C / k - c i, fun S ↦ ?_⟩
      have hkR : (k : ℝ) ≠ 0 := by positivity
      have hcomp_sum : ∑ i ∈ (complS S).1, c i = C - ∑ i ∈ S.1, c i := by
        have hadd := Finset.sum_add_sum_compl S.1 c
        dsimp [complS, C]
        linarith
      calc
        fDual S = ∑ i ∈ (complS S).1, c i := by
          dsimp [fDual]; rw [hc (complS S), sum_mul_johnsonCoord]
        _ = C - ∑ i ∈ S.1, c i := hcomp_sum
        _ = (C / k) * ∑ i : Fin n, johnsonCoord i S - ∑ i : Fin n, c i * johnsonCoord i S := by
          rw [sum_johnsonCoord, div_mul_cancel₀ _ hkR, sum_mul_johnsonCoord]
        _ = ∑ i : Fin n, (C / k - c i) * johnsonCoord i S := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    have htriv : IsJohnsonTrivial fDual := hdot fDual hfDualB hfDualD
    have hback : ∀ T : JohnsonScheme n (n - k), f T = fDual (uncomplS T) := fun T ↦ by
      dsimp [fDual, complS, uncomplS]
      congr 1; exact Subtype.ext (compl_compl T.1).symm
    rcases htriv with h0 | h1 | ⟨i, hi⟩ | ⟨i, hi⟩
    · left; funext T; rw [hback T, h0]; rfl
    · right; left; funext T; rw [hback T, h1]
    · right; right; right; refine ⟨i, ?_⟩
      funext T
      rw [hback T, congrFun hi (uncomplS T)]
      by_cases hiT : i ∈ T.1
      · have : i ∉ (uncomplS T).1 := by simp [uncomplS, hiT]
        simp [hiT, this]
      · have : i ∈ (uncomplS T).1 := by simp [uncomplS, hiT]
        simp [hiT, this]
    · right; right; left; refine ⟨i, ?_⟩
      funext T
      rw [hback T, congrFun hi (uncomplS T)]
      by_cases hiT : i ∈ T.1
      · have : i ∉ (uncomplS T).1 := by simp [uncomplS, hiT]
        simp [hiT, this]
      · have : i ∈ (uncomplS T).1 := by simp [uncomplS, hiT]
        simp [hiT, this]

/-! ### 2. Subset Construction Helpers and Direct Proof of Theorem A.1 -/

private lemma exists_slice_subset_disjoint {α : Type*}
    {U A D : Finset α} (hAU : A ⊆ U) (hdisj : Disjoint A D)
    {k : ℕ} (hAk : #A ≤ k) (hDU : k + #D ≤ #U) :
    ∃ S : Johnson.Slice α k, A ⊆ S.1 ∧ S.1 ⊆ U ∧ Disjoint S.1 D := by
  classical
  have hcard : k - #A ≤ #(U \ (A ∪ D)) := by
    have hsd := Finset.card_sdiff_add_card_inter U (A ∪ D)
    have hinter : #(U ∩ (A ∪ D)) ≤ #A + #D := by
      calc #(U ∩ (A ∪ D)) ≤ #(A ∪ D) := Finset.card_le_card Finset.inter_subset_right
        _ ≤ #A + #D := Finset.card_union_le A D
    omega
  obtain ⟨B, hBU, hBcard⟩ := Finset.exists_subset_card_eq hcard
  have hB_disj_A : Disjoint B A := Finset.disjoint_left.mpr fun x hxB hxA ↦
    (Finset.mem_sdiff.mp (hBU hxB)).2 (Finset.mem_union_left D hxA)
  have hB_disj_D : Disjoint B D := Finset.disjoint_left.mpr fun x hxB hxD ↦
    (Finset.mem_sdiff.mp (hBU hxB)).2 (Finset.mem_union_right A hxD)
  refine ⟨⟨A ∪ B, ?_⟩, Finset.subset_union_left,
    Finset.union_subset hAU (hBU.trans Finset.sdiff_subset),
    Finset.disjoint_union_left.mpr ⟨hdisj, hB_disj_D⟩⟩
  rw [Finset.card_union_of_disjoint hB_disj_A.symm, hBcard]
  omega

private lemma swap_one_diff {n k : ℕ} (c : Fin n → ℝ) (S : JohnsonScheme n k)
    {i j : Fin n} (hi : i ∈ S.1) (hj : j ∉ S.1) :
    ∃ S' : JohnsonScheme n k, (∑ x ∈ S.1, c x) - (∑ x ∈ S'.1, c x) = c i - c j := by
  have hj_erase : j ∉ S.1.erase i := fun h ↦ hj (Finset.mem_of_mem_erase h)
  have hcard : #(insert j (S.1.erase i)) = k := by
    rw [Finset.card_insert_of_notMem hj_erase, Finset.card_erase_add_one hi, S.2]
  refine ⟨⟨insert j (S.1.erase i), hcard⟩, ?_⟩
  have hS : ∑ x ∈ S.1, c x = c i + ∑ x ∈ S.1.erase i, c x :=
    (Finset.add_sum_erase S.1 c hi).symm
  have hS' : ∑ x ∈ insert j (S.1.erase i), c x = c j + ∑ x ∈ S.1.erase i, c x :=
    Finset.sum_insert hj_erase
  linarith

private lemma swap_two_diff {n k : ℕ} (c : Fin n → ℝ) (S : JohnsonScheme n k)
    {i j u v : Fin n} (hij : i ≠ j) (huv : u ≠ v)
    (hi : i ∈ S.1) (hj : j ∈ S.1) (hu : u ∉ S.1) (hv : v ∉ S.1) :
    ∃ S' : JohnsonScheme n k,
      (∑ x ∈ S.1, c x) - (∑ x ∈ S'.1, c x) = c i + c j - c u - c v := by
  let R := (S.1.erase i).erase j
  have hj_erase : j ∈ S.1.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hv_R : v ∉ R := fun h ↦ hv (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hu_ins : u ∉ insert v R := by
    simp only [Finset.mem_insert, huv, false_or]
    exact fun h ↦ hu (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hcardR : #R + 2 = k := by
    have h1 := Finset.card_erase_add_one hj_erase
    have h2 := Finset.card_erase_add_one hi
    rw [S.2] at h2
    dsimp [R]; omega
  have hcard' : #(insert u (insert v R)) = k := by
    rw [Finset.card_insert_of_notMem hu_ins, Finset.card_insert_of_notMem hv_R]
    omega
  refine ⟨⟨insert u (insert v R), hcard'⟩, ?_⟩
  have hS : ∑ x ∈ S.1, c x = c i + c j + ∑ x ∈ R, c x := by
    have h1 := (Finset.add_sum_erase S.1 c hi).symm
    have h2 := (Finset.add_sum_erase (S.1.erase i) c hj_erase).symm
    dsimp [R]; linarith
  have hS' : ∑ x ∈ insert u (insert v R), c x = c u + c v + ∑ x ∈ R, c x := by
    rw [Finset.sum_insert hu_ins, Finset.sum_insert hv_R]; ring
  linarith

/-- **Theorem A.1** (`exposition.tex:577-579`): If `2 ≤ k` and `2 ≤ n - k`, then `J(n, k)` is DOT.
Direct proof via single-element and two-element swaps. -/
theorem johnson_dot_of_two_le_min {n k : ℕ} (hk : 2 ≤ k) (hnk : 2 ≤ n - k) :
    IsJohnsonDOT n k := by
  intro f hfB hfD
  rcases hfD with ⟨c, hc⟩
  have hf_sum : ∀ S : JohnsonScheme n k, f S = ∑ x ∈ S.1, c x := fun S ↦ by
    rw [hc S, sum_mul_johnsonCoord]
  have hdiff_bool : ∀ S S' : JohnsonScheme n k,
      f S - f S' = -1 ∨ f S - f S' = 0 ∨ f S - f S' = 1 := fun S S' ↦ by
    rcases hfB S with h0 | h1 <;> rcases hfB S' with h0' | h1'
    · right; left; linarith
    · left; linarith
    · right; right; linarith
    · right; left; linarith
  have hpair_diff : ∀ i j : Fin n, i ≠ j →
      c i - c j = -1 ∨ c i - c j = 0 ∨ c i - c j = 1 := fun i j hij ↦ by
    obtain ⟨S, hiS, -, hdisj⟩ := exists_slice_subset_disjoint (U := Finset.univ) (k := k)
      (A := {i}) (D := {j}) (Finset.subset_univ _) (Finset.disjoint_singleton.mpr hij)
      (by rw [Finset.card_singleton]; omega)
      (by rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin]; omega)
    obtain ⟨S', hS'⟩ := swap_one_diff c S (hiS (Finset.mem_singleton_self i))
      (Finset.disjoint_singleton_right.mp hdisj)
    rw [← hf_sum S, ← hf_sum S'] at hS'
    rw [← hS']
    exact hdiff_bool S S'
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, by omega⟩⟩
  let c_min : ℝ := Finset.univ.inf' hne c
  have hc_min_le : ∀ i : Fin n, c_min ≤ c i := fun i ↦
    Finset.inf'_le c (Finset.mem_univ i)
  obtain ⟨i_min, -, hi_min⟩ := Finset.exists_mem_eq_inf' hne c
  let δ : Fin n → ℝ := fun i ↦ c i - c_min
  have hδ_min : δ i_min = 0 := by simp [δ, c_min, hi_min]
  have hδ_bool : ∀ i : Fin n, δ i = 0 ∨ δ i = 1 := fun i ↦ by
    have h0 : 0 ≤ c i - c i_min := by
      have := sub_nonneg.mpr (hc_min_le i)
      dsimp [c_min] at this
      rwa [hi_min] at this
    by_cases hii : i = i_min
    · left; subst hii; exact hδ_min
    · rcases hpair_diff i i_min hii with hm | hz | hp
      · exfalso; linarith
      · left; dsimp [δ, c_min]; rw [hi_min]; exact hz
      · right; dsimp [δ, c_min]; rw [hi_min]; exact hp
  have hquad_diff : ∀ i j u v : Fin n, i ≠ j → u ≠ v → i ≠ u → i ≠ v → j ≠ u → j ≠ v →
      ¬ (δ i = 1 ∧ δ j = 1 ∧ δ u = 0 ∧ δ v = 0) := by
    intro i j u v hij huv hiu hiv hju hjv ⟨hdi, hdj, hdu, hdv⟩
    have hdisj : Disjoint ({i, j} : Finset (Fin n)) {u, v} := by
      rw [Finset.disjoint_left]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> rintro (rfl | rfl) <;> contradiction
    have hAcard : #({i, j} : Finset (Fin n)) ≤ k := by
      rw [Finset.card_pair hij]; exact hk
    have hDcard : k + #({u, v} : Finset (Fin n)) ≤ #(Finset.univ : Finset (Fin n)) := by
      rw [Finset.card_pair huv, Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨S, hAS, -, hdisjS⟩ := exists_slice_subset_disjoint (U := Finset.univ) (k := k)
      (Finset.subset_univ _) hdisj hAcard hDcard
    have hiS : i ∈ S.1 := hAS (Finset.mem_insert_self i _)
    have hjS : j ∈ S.1 := hAS (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
    have huS : u ∉ S.1 := fun h ↦
      Finset.disjoint_left.mp hdisjS h (Finset.mem_insert_self u _)
    have hvS : v ∉ S.1 := fun h ↦
      Finset.disjoint_left.mp hdisjS h (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    obtain ⟨S', hS'⟩ := swap_two_diff c S hij huv hiS hjS huS hvS
    have hval : c i + c j - c u - c v = δ i + δ j - δ u - δ v := by
      dsimp [δ]; ring
    rw [← hf_sum S, ← hf_sum S', hval, hdi, hdj, hdu, hdv] at hS'
    rcases hdiff_bool S S' with h | h | h <;> linarith
  let P₁ : Finset (Fin n) := Finset.univ.filter fun i ↦ δ i = 1
  let P₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ δ i = 0
  have hcard_le : #P₁ ≤ 1 ∨ #P₀ ≤ 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨i, hiP₁, j, hjP₁, hij⟩ := Finset.one_lt_card.mp hnot.1
    obtain ⟨u, huP₀, v, hvP₀, huv⟩ := Finset.one_lt_card.mp hnot.2
    have hdi : δ i = 1 := (Finset.mem_filter.mp hiP₁).2
    have hdj : δ j = 1 := (Finset.mem_filter.mp hjP₁).2
    have hdu : δ u = 0 := (Finset.mem_filter.mp huP₀).2
    have hdv : δ v = 0 := (Finset.mem_filter.mp hvP₀).2
    exact hquad_diff i j u v hij huv
      (fun h ↦ by subst h; linarith) (fun h ↦ by subst h; linarith)
      (fun h ↦ by subst h; linarith) (fun h ↦ by subst h; linarith)
      ⟨hdi, hdj, hdu, hdv⟩
  have hkR : (k : ℝ) ≠ 0 := by positivity
  rcases hcard_le with hP₁ | hP₀
  · by_cases hP₁0 : #P₁ = 0
    · have hδ0 : ∀ i : Fin n, δ i = 0 := fun i ↦ by
        rcases hδ_bool i with h0 | h1
        · exact h0
        · exfalso
          have hi : i ∈ P₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
          have hpos : 0 < #P₁ := Finset.card_pos.mpr ⟨i, hi⟩
          omega
      have hc_eq : ∀ i : Fin n, c i = c_min := fun i ↦ by
        have := hδ0 i; dsimp [δ] at this; linarith
      have hf_const : ∀ S : JohnsonScheme n k, f S = k * c_min := fun S ↦ by
        rw [hf_sum S]
        simp_rw [hc_eq]
        rw [Finset.sum_const, nsmul_eq_mul, S.2]
      obtain ⟨S₀, -, -, -⟩ := exists_slice_subset_disjoint (U := Finset.univ) (k := k)
        (A := ∅) (D := ∅) (Finset.empty_subset Finset.univ) (Finset.disjoint_empty_left _)
        (by simp)
        (by rw [Finset.card_empty (α := Fin n), Finset.card_univ, Fintype.card_fin]; omega)
      rcases hfB S₀ with h0 | h1
      · left; funext S; rw [hf_const S, ← hf_const S₀, h0]; rfl
      · right; left; funext S; rw [hf_const S, ← hf_const S₀, h1]
    · have hP₁1 : #P₁ = 1 := by omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hP₁1
      have hδi₀ : δ i₀ = 1 := by
        have hmem : i₀ ∈ P₁ := hi₀ ▸ Finset.mem_singleton_self i₀
        exact (Finset.mem_filter.mp hmem).2
      have hδne : ∀ i : Fin n, i ≠ i₀ → δ i = 0 := fun i hne ↦ by
        rcases hδ_bool i with h0 | h1
        · exact h0
        · exfalso
          have hmem : i ∈ P₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
          rw [hi₀, Finset.mem_singleton] at hmem
          exact hne hmem
      obtain ⟨S₀, -, -, hdisj₀⟩ := exists_slice_subset_disjoint (U := Finset.univ) (k := k)
        (A := ∅) (D := {i₀}) (Finset.empty_subset Finset.univ) (Finset.disjoint_empty_left _)
        (by simp) (by rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin]; omega)
      have hi₀S₀ : i₀ ∉ S₀.1 := Finset.disjoint_singleton_right.mp hdisj₀
      obtain ⟨S₁, hAS₁, -, -⟩ := exists_slice_subset_disjoint (U := Finset.univ) (k := k)
        (A := {i₀}) (D := ∅) (Finset.subset_univ _) (Finset.disjoint_empty_right _)
        (by rw [Finset.card_singleton]; omega)
        (by rw [Finset.card_empty, Finset.card_univ, Fintype.card_fin]; omega)
      have hi₀S₁ : i₀ ∈ S₁.1 := hAS₁ (Finset.mem_singleton_self i₀)
      have hf_eq : ∀ S : JohnsonScheme n k, f S = k * c_min + johnsonCoord i₀ S := fun S ↦ by
        rw [hf_sum S]
        have hci : ∀ i : Fin n, c i = c_min + if i = i₀ then 1 else 0 := fun i ↦ by
          by_cases h : i = i₀
          · subst h; dsimp [δ] at hδi₀; simp; linarith
          · have h0 := hδne i h; dsimp [δ] at h0; simp [h]; linarith
        simp_rw [hci, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, S.2]
        by_cases hiS : i₀ ∈ S.1 <;> simp [hiS]
      have hfS₀ : f S₀ = k * c_min := by rw [hf_eq S₀]; simp [hi₀S₀]
      have hfS₁ : f S₁ = k * c_min + 1 := by rw [hf_eq S₁]; simp [hi₀S₁]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hc0 : c_min = 0 := by
        rcases hfB S₀ with h0 | h1 <;> rcases hfB S₁ with h0' | h1' <;> nlinarith
      right; right; left; refine ⟨i₀, ?_⟩
      funext S; rw [hf_eq S, hc0, mul_zero, zero_add]
  · have hi_memP₀ : i_min ∈ P₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδ_min⟩
    have hP₀pos : 0 < #P₀ := Finset.card_pos.mpr ⟨i_min, hi_memP₀⟩
    have hP₀1 : #P₀ = 1 := by omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hP₀1
    have hδi₀ : δ i₀ = 0 := by
      have hmem : i₀ ∈ P₀ := hi₀ ▸ Finset.mem_singleton_self i₀
      exact (Finset.mem_filter.mp hmem).2
    have hδne : ∀ i : Fin n, i ≠ i₀ → δ i = 1 := fun i hne ↦ by
      rcases hδ_bool i with h0 | h1
      · exfalso
        have hmem : i ∈ P₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
        rw [hi₀, Finset.mem_singleton] at hmem
        exact hne hmem
      · exact h1
    obtain ⟨S₀, -, -, hdisj₀⟩ := exists_slice_subset_disjoint (U := Finset.univ) (k := k)
      (A := ∅) (D := {i₀}) (Finset.empty_subset _) (Finset.disjoint_empty_left _)
      (by simp) (by rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin]; omega)
    have hi₀S₀ : i₀ ∉ S₀.1 := Finset.disjoint_singleton_right.mp hdisj₀
    obtain ⟨S₁, hAS₁, -, -⟩ := exists_slice_subset_disjoint (U := Finset.univ) (k := k)
      (A := {i₀}) (D := ∅) (Finset.subset_univ _) (Finset.disjoint_empty_right _)
      (by rw [Finset.card_singleton]; omega)
      (by rw [Finset.card_empty, Finset.card_univ, Fintype.card_fin]; omega)
    have hi₀S₁ : i₀ ∈ S₁.1 := hAS₁ (Finset.mem_singleton_self i₀)
    have hf_eq : ∀ S : JohnsonScheme n k,
        f S = k * (c_min + 1) - johnsonCoord i₀ S := fun S ↦ by
      rw [hf_sum S]
      have hci : ∀ i : Fin n, c i = (c_min + 1) - if i = i₀ then 1 else 0 := fun i ↦ by
        by_cases h : i = i₀
        · subst h; dsimp [δ] at hδi₀; simp; linarith
        · have h1 := hδne i h; dsimp [δ] at h1; simp [h]; linarith
      simp_rw [hci, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, S.2]
      by_cases hiS : i₀ ∈ S.1 <;> simp [hiS]
    have hfS₀ : f S₀ = k * (c_min + 1) := by rw [hf_eq S₀]; simp [hi₀S₀]
    have hfS₁ : f S₁ = k * (c_min + 1) - 1 := by rw [hf_eq S₁]; simp [hi₀S₁]
    have hc1 : (k : ℝ) * (c_min + 1) = 1 := by
      rcases hfB S₀ with h0 | h1 <;> rcases hfB S₁ with h0' | h1' <;> linarith
    right; right; right; refine ⟨i₀, ?_⟩
    funext S; rw [hf_eq S, hc1]

/-! ### 3. Johnson Graph, Restriction Table, and Proposition A.2 -/

/-- The Johnson graph `G(n, r)` on `JohnsonScheme n r`, where two `r`-subsets are adjacent iff
their intersection has cardinality `r - 1`. -/
@[nolint defsWithUnderscore]
abbrev johnsonGraph (n r : ℕ) : SimpleGraph (JohnsonScheme n r) :=
  SimpleGraph.johnsonGraph (Fin n) r

/-- Two `r`-subsets in `JohnsonScheme n r` are adjacent in `johnsonGraph n r` iff their
intersection has size `r - 1` (expressed without truncated subtraction as `#(S.1 ∩ T.1) + 1 = r`).
-/
theorem johnsonGraph_adj (n r : ℕ) (S T : JohnsonScheme n r) :
    (johnsonGraph n r).Adj S T ↔ #(S.1 ∩ T.1) + 1 = r :=
  SimpleGraph.johnsonGraph_adj r S T

/-- The Johnson graph `johnsonGraph n r` is connected whenever `r ≤ n`. -/
theorem johnsonGraph_connected {n r : ℕ} (hrn : r ≤ n) : (johnsonGraph n r).Connected :=
  SimpleGraph.connected_johnsonGraph (V := Fin n) (by simpa using hrn)

private def ResZero {n' k : ℕ} (f : JohnsonScheme n' k → ℝ) (U : Finset (Fin n')) : Prop :=
  ∀ A : JohnsonScheme n' k, A.1 ⊆ U → f A = 0

private def ResCoord {n' k : ℕ} (f : JohnsonScheme n' k → ℝ)
    (U : Finset (Fin n')) (i : Fin n') : Prop :=
  ∀ A : JohnsonScheme n' k, A.1 ⊆ U → f A = johnsonCoord i A

private def ResPos {n' k : ℕ} (f : JohnsonScheme n' k → ℝ) (U : Finset (Fin n')) : Prop :=
  ResZero f U ∨ ∃ i ∈ U, ResCoord f U i

private lemma walk_preserve {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    (hstep : ∀ {x y : V}, G.Adj x y → P x → P y) {u v : V} (w : G.Walk u v) (hu : P u) :
    P v := by
  induction w with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hstep hadj hu)

private lemma resPos_or_one_sub_of_dot {n' n k : ℕ} (hdot : IsJohnsonDOT n k)
    {f : JohnsonScheme n' k → ℝ} (hfB : IsJohnsonBoolean f) (hfD : IsJohnsonDegreeOne f)
    (S : JohnsonScheme n' n) :
    ResPos f S.1 ∨ ResPos (fun A ↦ 1 - f A) S.1 := by
  rcases hfD with ⟨c, hc⟩
  let e : S.1 ≃ Fin n := S.1.equivFinOfCardEq S.2
  let ι : Fin n ↪ Fin n' := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let lift : JohnsonScheme n k → JohnsonScheme n' k := fun A ↦ ⟨A.1.map ι, by simp [A.2]⟩
  let fS : JohnsonScheme n k → ℝ := fun A ↦ f (lift A)
  have hfSB : IsJohnsonBoolean fS := fun A ↦ hfB (lift A)
  have hfSD : IsJohnsonDegreeOne fS := by
    refine ⟨fun j ↦ c (ι j), fun A ↦ ?_⟩
    dsimp [fS]
    rw [hc (lift A), sum_mul_johnsonCoord, sum_mul_johnsonCoord]
    exact Finset.sum_map A.1 ι c
  have htriv : IsJohnsonTrivial fS := hdot fS hfSB hfSD
  have hback : ∀ B : JohnsonScheme n' k, B.1 ⊆ S.1 →
      ∃ A : JohnsonScheme n k, lift A = B ∧
        ∀ j : Fin n, johnsonCoord j A = johnsonCoord (ι j) B := by
    intro B hBS
    let Bsub : Finset S.1 := B.1.subtype (· ∈ S.1)
    let A₁ : Finset (Fin n) := Bsub.map e.toEmbedding
    have hBsub_card : #Bsub = k := by
      suffices h : #((B.1).subtype (· ∈ S.1)) = #B.1 from h.trans B.2
      refine Finset.card_bij (fun x _ ↦ x.1)
        (fun x hx ↦ Finset.mem_subtype.mp hx)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        fun x hx ↦ ⟨⟨x, hBS hx⟩, Finset.mem_subtype.mpr hx, rfl⟩
    have hAcard : #A₁ = k := by rw [Finset.card_map, hBsub_card]
    let A : JohnsonScheme n k := ⟨A₁, hAcard⟩
    refine ⟨A, Subtype.ext ?_, fun j ↦ ?_⟩
    · ext x
      simp only [lift, A, A₁, Bsub, ι, Finset.mem_map, Equiv.coe_toEmbedding,
        Function.Embedding.trans_apply, Function.Embedding.coe_subtype, Finset.mem_subtype]
      constructor
      · rintro ⟨j, ⟨⟨y, hyS⟩, hyB, rfl⟩, rfl⟩
        simpa using hyB
      · intro hxB
        refine ⟨e ⟨x, hBS hxB⟩, ⟨⟨x, hBS hxB⟩, hxB, rfl⟩, ?_⟩
        simp
    · by_cases hjA : j ∈ A.1
      · have hjB : ι j ∈ B.1 := by
          obtain ⟨⟨y, hyS⟩, hyB, hyj⟩ := Finset.mem_map.mp hjA
          have heq : (e.symm j).1 = y := by
            have := congrArg e.symm hyj
            simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply] at this
            exact congrArg Subtype.val this.symm
          dsimp [ι]
          rw [heq]
          exact Finset.mem_subtype.mp hyB
        simp [hjA, hjB]
      · have hjB : ι j ∉ B.1 := fun hmem ↦ by
          apply hjA
          refine Finset.mem_map.mpr ⟨⟨ι j, hBS hmem⟩, Finset.mem_subtype.mpr hmem, ?_⟩
          simp [ι]
        simp [hjA, hjB]
  rcases htriv with h0 | h1 | ⟨j, hj⟩ | ⟨j, hj⟩
  · left; left
    intro B hBS
    obtain ⟨A, hAB, -⟩ := hback B hBS
    rw [← hAB]; exact congrFun h0 A
  · right; left
    intro B hBS
    obtain ⟨A, hAB, -⟩ := hback B hBS
    have hA1 : fS A = 1 := congrFun h1 A
    rw [← hAB]; dsimp [fS] at hA1; linarith
  · left; right
    refine ⟨ι j, (e.symm j).2, fun B hBS ↦ ?_⟩
    obtain ⟨A, hAB, hcoord⟩ := hback B hBS
    rw [← hcoord j, ← hAB]
    exact congrFun hj A
  · right; right
    refine ⟨ι j, (e.symm j).2, fun B hBS ↦ ?_⟩
    obtain ⟨A, hAB, hcoord⟩ := hback B hBS
    have hA1 : fS A = 1 - johnsonCoord j A := congrFun hj A
    rw [← hcoord j, ← hAB]; dsimp [fS] at hA1; linarith

private lemma not_resPos_and_one_sub {n' k : ℕ} (hk : 2 ≤ k)
    {f : JohnsonScheme n' k → ℝ} {U : Finset (Fin n')} (hkU : k + 1 ≤ #U)
    (hpos : ResPos f U) (hneg : ResPos (fun A ↦ 1 - f A) U) : False := by
  have hcontra : ∀ A : JohnsonScheme n' k, A.1 ⊆ U → f A + (1 - f A) = 1 := fun _ _ ↦ by ring
  rcases hpos with h0 | ⟨i, hiU, hi⟩ <;> rcases hneg with h1 | ⟨j, hjU, hj⟩
  · obtain ⟨A, -, hAU, -⟩ := exists_slice_subset_disjoint (U := U) (k := k) (A := ∅) (D := ∅)
      (Finset.empty_subset _) (Finset.disjoint_empty_left _) (by simp) (by simp; omega)
    have h0' := h0 A hAU; have h1' : 1 - f A = 0 := h1 A hAU; linarith
  · obtain ⟨A, -, hAU, hdisj⟩ := exists_slice_subset_disjoint (U := U) (k := k) (A := ∅) (D := {j})
      (Finset.empty_subset _) (Finset.disjoint_empty_left _) (by simp) (by simp; omega)
    have hjA : j ∉ A.1 := Finset.disjoint_singleton_right.mp hdisj
    have h0' := h0 A hAU; have hj' : 1 - f A = johnsonCoord j A := hj A hAU
    simp [hjA] at hj'; linarith
  · obtain ⟨A, -, hAU, hdisj⟩ := exists_slice_subset_disjoint (U := U) (k := k) (A := ∅) (D := {i})
      (Finset.empty_subset _) (Finset.disjoint_empty_left _) (by simp) (by simp; omega)
    have hiA : i ∉ A.1 := Finset.disjoint_singleton_right.mp hdisj
    have hi' := hi A hAU; have h1' : 1 - f A = 0 := h1 A hAU
    simp [hiA] at hi'; linarith
  · by_cases hij : i = j
    · subst hij
      obtain ⟨A, -, hAU, -⟩ := exists_slice_subset_disjoint (U := U) (k := k) (A := ∅) (D := ∅)
        (Finset.empty_subset _) (Finset.disjoint_empty_left _) (by simp) (by simp; omega)
      have hi' := hi A hAU; have hj' : 1 - f A = johnsonCoord i A := hj A hAU
      rcases johnsonCoord_eq_zero_or_one i A with h | h <;> linarith
    · obtain ⟨A, hAA, hAU, -⟩ := exists_slice_subset_disjoint (U := U) (k := k)
        (A := {i, j}) (D := ∅)
        (Finset.insert_subset_iff.mpr ⟨hiU, Finset.singleton_subset_iff.mpr hjU⟩)
        (Finset.disjoint_empty_right _)
        (by rw [Finset.card_pair hij]; exact hk) (by simp; omega)
      have hiA : i ∈ A.1 := hAA (Finset.mem_insert_self i _)
      have hjA : j ∈ A.1 := hAA (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
      have hi' := hi A hAU; have hj' : 1 - f A = johnsonCoord j A := hj A hAU
      simp [hiA, hjA] at hi' hj'; linarith

private lemma resPos_mono {n' k : ℕ} {f : JohnsonScheme n' k → ℝ}
    {T S : Finset (Fin n')} (hTS : T ⊆ S) (hS : ResPos f S) : ResPos f T := by
  rcases hS with h0 | ⟨i, hiS, hi⟩
  · left; exact fun A hAT ↦ h0 A (hAT.trans hTS)
  · by_cases hiT : i ∈ T
    · right; exact ⟨i, hiT, fun A hAT ↦ hi A (hAT.trans hTS)⟩
    · left; intro A hAT
      have hiA : i ∉ A.1 := fun h ↦ hiT (hAT h)
      rw [hi A (hAT.trans hTS), johnsonCoord_of_notMem hiA]

private lemma resCoord_unique {n' k : ℕ} (hk : 2 ≤ k) {f : JohnsonScheme n' k → ℝ}
    {U : Finset (Fin n')} (hkU : k + 1 ≤ #U) {i j : Fin n'}
    (hiU : i ∈ U) (_hjU : j ∈ U) (hi : ResCoord f U i) (hj : ResCoord f U j) : i = j := by
  by_contra hij
  obtain ⟨A, hAA, hAU, hdisj⟩ := exists_slice_subset_disjoint (U := U) (k := k)
    (A := {i}) (D := {j})
    (Finset.singleton_subset_iff.mpr hiU) (Finset.disjoint_singleton.mpr hij)
    (by simp; omega) (by simp; omega)
  have hiA : i ∈ A.1 := hAA (Finset.mem_singleton_self i)
  have hjA : j ∉ A.1 := Finset.disjoint_singleton_right.mp hdisj
  have heq := (hi A hAU).symm.trans (hj A hAU)
  simp [hiA, hjA] at heq

private lemma not_resZero_and_resCoord {n' k : ℕ} (hk : 2 ≤ k) {f : JohnsonScheme n' k → ℝ}
    {U : Finset (Fin n')} (hkU : k ≤ #U) {i : Fin n'} (hiU : i ∈ U)
    (h0 : ResZero f U) (hi : ResCoord f U i) : False := by
  obtain ⟨A, hAA, hAU, -⟩ := exists_slice_subset_disjoint (U := U) (k := k)
    (A := {i}) (D := ∅)
    (Finset.singleton_subset_iff.mpr hiU) (Finset.disjoint_empty_right _)
    (by simp; omega) (by simp; omega)
  have hiA : i ∈ A.1 := hAA (Finset.mem_singleton_self i)
  have heq := (h0 A hAU).symm.trans (hi A hAU)
  simp [hiA] at heq

private lemma resCoord_of_mem_of_exists {n' n k : ℕ} (hk : 2 ≤ k) (hkn : k + 2 ≤ n)
    (hnn' : n ≤ n') {f : JohnsonScheme n' k → ℝ}
    (hpos : ∀ S : JohnsonScheme n' n, ResPos f S.1)
    {i₀ : Fin n'} {S₀ : JohnsonScheme n' n} (hi₀ : i₀ ∈ S₀.1) (hres₀ : ResCoord f S₀.1 i₀)
    {S : JohnsonScheme n' n} (hi : i₀ ∈ S.1) : ResCoord f S.1 i₀ := by
  let V₀ := {j : Fin n' // j ≠ i₀}
  have hcardV₀ : Fintype.card V₀ = n' - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    congr 1
  have hconn : (SimpleGraph.johnsonGraph V₀ (n - 1)).Connected :=
    SimpleGraph.connected_johnsonGraph (by rw [hcardV₀]; omega)
  let toSub : ∀ W : JohnsonScheme n' n, i₀ ∈ W.1 → Johnson.Slice V₀ (n - 1) := fun W hiW ↦
    ⟨(W.1.erase i₀).subtype (· ≠ i₀), by
      have hWk : #W.1 = n := W.2
      have hcard_sub : #((W.1.erase i₀).subtype (· ≠ i₀)) = #(W.1.erase i₀) := by
        refine Finset.card_bij (fun x _ ↦ x.1)
          (fun x hx ↦ Finset.mem_subtype.mp hx)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          fun x hx ↦ ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_subtype.mpr hx, rfl⟩
      rw [hcard_sub]
      have h2 := Finset.card_erase_add_one hiW
      rw [hWk] at h2
      omega⟩
  let ofSub : Johnson.Slice V₀ (n - 1) → JohnsonScheme n' n := fun U ↦
    ⟨insert i₀ (U.1.map (Function.Embedding.subtype _)), by
      have hnot : i₀ ∉ U.1.map (Function.Embedding.subtype _) := fun h ↦ by
        obtain ⟨⟨j, hj⟩, -, heq⟩ := Finset.mem_map.mp h
        exact hj heq
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, U.2]; omega⟩
  have hofSub_toSub : ∀ W (hiW : i₀ ∈ W.1), ofSub (toSub W hiW) = W := fun W hiW ↦ by
    apply Subtype.ext
    ext x
    simp only [ofSub, toSub, Finset.mem_insert, Finset.mem_map, Function.Embedding.coe_subtype,
      Finset.mem_subtype, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨⟨y, hy⟩, ⟨_, hyW⟩, rfl⟩)
      · exact hiW
      · exact hyW
    · intro hxW
      by_cases hxi : x = i₀
      · left; exact hxi
      · right; exact ⟨⟨x, hxi⟩, ⟨hxi, hxW⟩, rfl⟩
  have hstep : ∀ {U U' : Johnson.Slice V₀ (n - 1)},
      (SimpleGraph.johnsonGraph V₀ (n - 1)).Adj U U' →
      ResCoord f (ofSub U).1 i₀ → ResCoord f (ofSub U').1 i₀ := by
    intro U U' hadj hU
    rw [SimpleGraph.johnsonGraph_adj] at hadj
    let W := ofSub U
    let W' := ofSub U'
    let T := W.1 ∩ W'.1
    have hTS : T ⊆ W.1 := Finset.inter_subset_left
    have hTS' : T ⊆ W'.1 := Finset.inter_subset_right
    have hi₀W : i₀ ∈ W.1 := Finset.mem_insert_self i₀ _
    have hi₀W' : i₀ ∈ W'.1 := Finset.mem_insert_self i₀ _
    have hi₀T : i₀ ∈ T := Finset.mem_inter.mpr ⟨hi₀W, hi₀W'⟩
    have hT_eq : T = insert i₀ ((U.1 ∩ U'.1).map (Function.Embedding.subtype _)) := by
      ext x
      simp only [T, W, W', ofSub, Finset.mem_inter, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨rfl | ⟨⟨a, ha⟩, haU, rfl⟩, h2⟩
        · exact Or.inl rfl
        · rcases h2 with h2 | ⟨⟨b, hb⟩, hbU', hab⟩
          · exact (ha h2).elim
          · right
            have hab' : (⟨a, ha⟩ : V₀) = ⟨b, hb⟩ := Subtype.ext hab.symm
            exact ⟨⟨a, ha⟩, ⟨haU, hab' ▸ hbU'⟩, rfl⟩
      · rintro (rfl | ⟨⟨a, ha⟩, haUU', rfl⟩)
        · exact ⟨Or.inl rfl, Or.inl rfl⟩
        · exact ⟨Or.inr ⟨⟨a, ha⟩, haUU'.1, rfl⟩, Or.inr ⟨⟨a, ha⟩, haUU'.2, rfl⟩⟩
    have hTcard : #T = n - 1 := by
      have hnot : i₀ ∉ (U.1 ∩ U'.1).map (Function.Embedding.subtype _) := fun h ↦ by
        obtain ⟨⟨j, hj⟩, -, heq⟩ := Finset.mem_map.mp h
        exact hj heq
      rw [hT_eq, Finset.card_insert_of_notMem hnot, Finset.card_map]
      exact hadj
    have hT_coord : ResCoord f T i₀ := fun A hAT ↦ hU A (hAT.trans hTS)
    rcases hpos W' with hW'0 | ⟨i₁, hi₁W', hW'i₁⟩
    · exfalso
      exact not_resZero_and_resCoord hk (by omega) hi₀T
        (fun A hAT ↦ hW'0 A (hAT.trans hTS')) hT_coord
    · by_cases hi₁T : i₁ ∈ T
      · have hi₁_eq : i₁ = i₀ :=
          resCoord_unique hk (by omega) hi₁T hi₀T (fun A hAT ↦ hW'i₁ A (hAT.trans hTS')) hT_coord
        subst hi₁_eq; exact hW'i₁
      · exfalso
        have hT0 : ResZero f T := fun A hAT ↦ by
          have hi₁A : i₁ ∉ A.1 := fun h ↦ hi₁T (hAT h)
          rw [hW'i₁ A (hAT.trans hTS'), johnsonCoord_of_notMem hi₁A]
        exact not_resZero_and_resCoord hk (by omega) hi₀T hT0 hT_coord
  obtain ⟨w⟩ := hconn.preconnected (toSub S₀ hi₀) (toSub S hi)
  have hstart : ResCoord f (ofSub (toSub S₀ hi₀)).1 i₀ := by
    rw [hofSub_toSub S₀ hi₀]; exact hres₀
  have hend := walk_preserve hstep w hstart
  rwa [hofSub_toSub S hi] at hend

private lemma johnson_dot_step_pos {n' n k : ℕ} (hk : 2 ≤ k) (hkn : k + 2 ≤ n) (hnn' : n ≤ n')
    {f : JohnsonScheme n' k → ℝ} (hpos : ∀ S : JohnsonScheme n' n, ResPos f S.1) :
    IsJohnsonTrivial f := by
  by_cases hex : ∃ (S₀ : JohnsonScheme n' n) (i₀ : Fin n'),
      i₀ ∈ S₀.1 ∧ ResCoord f S₀.1 i₀
  · rcases hex with ⟨S₀, i₀, hi₀S₀, hres₀⟩
    have h_all : ∀ S : JohnsonScheme n' n, ∀ A : JohnsonScheme n' k, A.1 ⊆ S.1 →
        f A = johnsonCoord i₀ A := fun S A hAS ↦ by
      by_cases hi₀S : i₀ ∈ S.1
      · exact resCoord_of_mem_of_exists hk hkn hnn' hpos hi₀S₀ hres₀ hi₀S A hAS
      · have hS0 : ResZero f S.1 := by
          rcases hpos S with h0 | ⟨i₁, hi₁S, hres₁⟩
          · exact h0
          · exfalso
            have hi_ne : i₀ ≠ i₁ := fun h ↦ hi₀S (h ▸ hi₁S)
            obtain ⟨W, hAW, -, -⟩ := exists_slice_subset_disjoint (U := Finset.univ) (k := n)
              (A := {i₀, i₁}) (D := ∅) (Finset.subset_univ _) (Finset.disjoint_empty_right _)
              (by rw [Finset.card_pair hi_ne]; omega)
              (by rw [Finset.card_empty, Finset.card_univ, Fintype.card_fin]; omega)
            have hi₀W : i₀ ∈ W.1 := hAW (Finset.mem_insert_self i₀ _)
            have hi₁W : i₁ ∈ W.1 := hAW (Finset.mem_insert_of_mem (Finset.mem_singleton_self i₁))
            have hW0 := resCoord_of_mem_of_exists hk hkn hnn' hpos hi₀S₀ hres₀ hi₀W
            have hW1 := resCoord_of_mem_of_exists hk hkn hnn' hpos hi₁S hres₁ hi₁W
            exact hi_ne (resCoord_unique hk (by rw [W.2]; omega) hi₀W hi₁W hW0 hW1)
        have hi₀A : i₀ ∉ A.1 := fun h ↦ hi₀S (hAS h)
        rw [hS0 A hAS, johnsonCoord_of_notMem hi₀A]
    right; right; left; refine ⟨i₀, ?_⟩
    funext A
    obtain ⟨S, hAS, -, -⟩ := exists_slice_subset_disjoint (U := Finset.univ) (k := n)
      (A := A.1) (D := ∅) (Finset.subset_univ _) (Finset.disjoint_empty_right _)
      (by rw [A.2]; omega) (by rw [Finset.card_empty, Finset.card_univ, Fintype.card_fin]; omega)
    exact h_all S A hAS
  · push Not at hex
    left; funext A
    obtain ⟨S, hAS, -, -⟩ := exists_slice_subset_disjoint (U := Finset.univ) (k := n)
      (A := A.1) (D := ∅) (Finset.subset_univ _) (Finset.disjoint_empty_right _)
      (by rw [A.2]; omega) (by rw [Finset.card_empty, Finset.card_univ, Fintype.card_fin]; omega)
    rcases hpos S with h0 | ⟨i, hiS, hcoord⟩
    · exact h0 A hAS
    · exact absurd hcoord (hex S i hiS)

/-- Restriction step for `k + 2 ≤ n` via the restriction table and Johnson graph connectivity. -/
theorem johnson_dot_step_of_add_two_le {n k : ℕ} (hk : 2 ≤ k) (hkn : k + 2 ≤ n)
    (hdot : IsJohnsonDOT n k) : ∀ n' : ℕ, n ≤ n' → IsJohnsonDOT n' k := by
  intro n' hnn' f hfB hfD
  have hS_dich : ∀ S : JohnsonScheme n' n,
      ResPos f S.1 ∨ ResPos (fun A ↦ 1 - f A) S.1 := fun S ↦
    resPos_or_one_sub_of_dot hdot hfB hfD S
  have hS_disj : ∀ S : JohnsonScheme n' n,
      ¬ (ResPos f S.1 ∧ ResPos (fun A ↦ 1 - f A) S.1) := fun S ⟨hp, hn⟩ ↦
    not_resPos_and_one_sub hk (by rw [S.2]; omega) hp hn
  have hadj_pos : ∀ {S S' : JohnsonScheme n' n},
      (johnsonGraph n' n).Adj S S' → ResPos f S.1 → ResPos f S'.1 := by
    intro S S' hadj hS
    rw [johnsonGraph_adj] at hadj
    have hTpos : ResPos f (S.1 ∩ S'.1) := resPos_mono Finset.inter_subset_left hS
    rcases hS_dich S' with hS' | hS'neg
    · exact hS'
    · exfalso
      have hTneg : ResPos (fun A ↦ 1 - f A) (S.1 ∩ S'.1) :=
        resPos_mono Finset.inter_subset_right hS'neg
      exact not_resPos_and_one_sub hk (by omega) hTpos hTneg
  by_cases hex : ∃ S₀ : JohnsonScheme n' n, ResPos f S₀.1
  · obtain ⟨S₀, hS₀⟩ := hex
    have hall : ∀ S : JohnsonScheme n' n, ResPos f S.1 := fun S ↦ by
      obtain ⟨w⟩ := (johnsonGraph_connected hnn').preconnected S₀ S
      exact walk_preserve hadj_pos w hS₀
    exact johnson_dot_step_pos hk hkn hnn' hall
  · push Not at hex
    have hall_neg : ∀ S : JohnsonScheme n' n, ResPos (fun A ↦ 1 - f A) S.1 := fun S ↦
      (hS_dich S).resolve_left (hex S)
    exact (isJohnsonTrivial_one_sub_iff f).mp (johnson_dot_step_pos hk hkn hnn' hall_neg)

/-- **Proposition A.2** (`exposition.tex:596-598`): If `2 ≤ k < n` and `J(n, k)` is DOT, then
`J(n', k)` is DOT for all `n' ≥ n`. Uses the restriction-table proof when `k + 2 ≤ n` and
discharges `n = k + 1 < n'` via `johnson_dot_of_two_le_min`. -/
theorem johnson_dot_step {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n) (hdot : IsJohnsonDOT n k) :
    ∀ n' : ℕ, n ≤ n' → IsJohnsonDOT n' k := by
  intro n' hnn'
  by_cases hn_eq : n' = n
  · subst hn_eq; exact hdot
  · by_cases hkn2 : k + 2 ≤ n
    · exact johnson_dot_step_of_add_two_le hk hkn2 hdot n' hnn'
    · exact johnson_dot_of_two_le_min hk (by omega)

/-! ### 4. Base Case `J(4, 2)` and Alternative Deduction of Theorem A.1 -/

private lemma fin4_pair_mem_sum {c : Fin 4 → ℝ} (S : JohnsonScheme 4 2) :
    ∑ x ∈ S.1, c x = c 0 * johnsonCoord 0 S + c 1 * johnsonCoord 1 S +
      c 2 * johnsonCoord 2 S + c 3 * johnsonCoord 3 S := by
  rw [← sum_mul_johnsonCoord c S, Fin.sum_univ_four]

private lemma fin4_coord_sum (S : JohnsonScheme 4 2) :
    johnsonCoord 0 S + johnsonCoord 1 S + johnsonCoord 2 S + johnsonCoord 3 S = 2 := by
  have h := sum_johnsonCoord S
  rw [Fin.sum_univ_four] at h
  simpa using h

private lemma fin4_eq_coord_0 {c : Fin 4 → ℝ} {f : JohnsonScheme 4 2 → ℝ}
    (hf : ∀ S : JohnsonScheme 4 2, f S = ∑ x ∈ S.1, c x)
    (h0 : c 0 = 1) (h1 : c 1 = 0) (h2 : c 2 = 0) (h3 : c 3 = 0) :
    f = johnsonCoord 0 := by
  funext S; rw [hf S, fin4_pair_mem_sum, h0, h1, h2, h3]; ring

private lemma fin4_eq_coord_1 {c : Fin 4 → ℝ} {f : JohnsonScheme 4 2 → ℝ}
    (hf : ∀ S : JohnsonScheme 4 2, f S = ∑ x ∈ S.1, c x)
    (h0 : c 0 = 0) (h1 : c 1 = 1) (h2 : c 2 = 0) (h3 : c 3 = 0) :
    f = johnsonCoord 1 := by
  funext S; rw [hf S, fin4_pair_mem_sum, h0, h1, h2, h3]; ring

private lemma fin4_eq_coord_2 {c : Fin 4 → ℝ} {f : JohnsonScheme 4 2 → ℝ}
    (hf : ∀ S : JohnsonScheme 4 2, f S = ∑ x ∈ S.1, c x)
    (h0 : c 0 = 0) (h1 : c 1 = 0) (h2 : c 2 = 1) (h3 : c 3 = 0) :
    f = johnsonCoord 2 := by
  funext S; rw [hf S, fin4_pair_mem_sum, h0, h1, h2, h3]; ring

private lemma fin4_eq_coord_3 {c : Fin 4 → ℝ} {f : JohnsonScheme 4 2 → ℝ}
    (hf : ∀ S : JohnsonScheme 4 2, f S = ∑ x ∈ S.1, c x)
    (h0 : c 0 = 0) (h1 : c 1 = 0) (h2 : c 2 = 0) (h3 : c 3 = 1) :
    f = johnsonCoord 3 := by
  funext S; rw [hf S, fin4_pair_mem_sum, h0, h1, h2, h3]; ring

private lemma fin4_eq_one_sub_coord_0 {c : Fin 4 → ℝ} {f : JohnsonScheme 4 2 → ℝ}
    (hf : ∀ S : JohnsonScheme 4 2, f S = ∑ x ∈ S.1, c x)
    (h0 : c 0 = -(1 / 2)) (h1 : c 1 = 1 / 2) (h2 : c 2 = 1 / 2) (h3 : c 3 = 1 / 2) :
    f = fun S ↦ 1 - johnsonCoord 0 S := by
  funext S; have hc2 := fin4_coord_sum S; rw [hf S, fin4_pair_mem_sum, h0, h1, h2, h3]; linarith

private lemma fin4_eq_one_sub_coord_1 {c : Fin 4 → ℝ} {f : JohnsonScheme 4 2 → ℝ}
    (hf : ∀ S : JohnsonScheme 4 2, f S = ∑ x ∈ S.1, c x)
    (h0 : c 0 = 1 / 2) (h1 : c 1 = -(1 / 2)) (h2 : c 2 = 1 / 2) (h3 : c 3 = 1 / 2) :
    f = fun S ↦ 1 - johnsonCoord 1 S := by
  funext S; have hc2 := fin4_coord_sum S; rw [hf S, fin4_pair_mem_sum, h0, h1, h2, h3]; linarith

private lemma fin4_eq_one_sub_coord_2 {c : Fin 4 → ℝ} {f : JohnsonScheme 4 2 → ℝ}
    (hf : ∀ S : JohnsonScheme 4 2, f S = ∑ x ∈ S.1, c x)
    (h0 : c 0 = 1 / 2) (h1 : c 1 = 1 / 2) (h2 : c 2 = -(1 / 2)) (h3 : c 3 = 1 / 2) :
    f = fun S ↦ 1 - johnsonCoord 2 S := by
  funext S; have hc2 := fin4_coord_sum S; rw [hf S, fin4_pair_mem_sum, h0, h1, h2, h3]; linarith

private lemma fin4_eq_one_sub_coord_3 {c : Fin 4 → ℝ} {f : JohnsonScheme 4 2 → ℝ}
    (hf : ∀ S : JohnsonScheme 4 2, f S = ∑ x ∈ S.1, c x)
    (h0 : c 0 = 1 / 2) (h1 : c 1 = 1 / 2) (h2 : c 2 = 1 / 2) (h3 : c 3 = -(1 / 2)) :
    f = fun S ↦ 1 - johnsonCoord 3 S := by
  funext S; have hc2 := fin4_coord_sum S; rw [hf S, fin4_pair_mem_sum, h0, h1, h2, h3]; linarith

/-- Direct base case: `J(4, 2)` is degree-one trivial. -/
theorem johnson_dot_four_two : IsJohnsonDOT 4 2 := by
  intro f hfB hfD
  rcases hfD with ⟨c, hc⟩
  have hf_sum : ∀ S : JohnsonScheme 4 2, f S = ∑ x ∈ S.1, c x := fun S ↦ by
    rw [hc S, sum_mul_johnsonCoord]
  let pair : ∀ i j : Fin 4, i ≠ j → JohnsonScheme 4 2 := fun i j hij ↦
    ⟨{i, j}, Finset.card_pair hij⟩
  have hpair : ∀ (i j : Fin 4) (hij : i ≠ j), f (pair i j hij) = c i + c j := fun i j hij ↦ by
    rw [hf_sum, Finset.sum_pair hij]
  let S₀₁ := pair 0 1 (by decide)
  let S₂₃ := pair 2 3 (by decide)
  let S₀₂ := pair 0 2 (by decide)
  let S₀₃ := pair 0 3 (by decide)
  let s : ℝ := c 0 + c 1 + c 2 + c 3
  have hs_sum : f S₀₁ + f S₂₃ = s := by
    rw [hpair 0 1 (by decide), hpair 2 3 (by decide)]; dsimp [s]; ring
  have hcompl : ∀ S : JohnsonScheme 4 2,
      ∃ S' : JohnsonScheme 4 2, f S + f S' = s := fun S ↦ by
    refine ⟨⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]⟩, ?_⟩
    rw [hf_sum S, hf_sum, Finset.sum_add_sum_compl, Fin.sum_univ_four]
  have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 := by
    rcases hfB S₀₁ with h0 | h1 <;> rcases hfB S₂₃ with h0' | h1'
    · left; linarith
    · right; left; linarith
    · right; left; linarith
    · right; right; linarith
  rcases hs_cases with hs0 | hs1 | hs2
  · left; funext S
    obtain ⟨S', hSS'⟩ := hcompl S
    rcases hfB S with h0 | h1 <;> rcases hfB S' with h0' | h1' <;>
      simp only [Pi.zero_apply] <;> linarith
  · have ha₁ : c 0 + c 1 = 0 ∨ c 0 + c 1 = 1 := by
      have h := hfB S₀₁; rwa [hpair 0 1 (by decide)] at h
    have ha₂ : c 0 + c 2 = 0 ∨ c 0 + c 2 = 1 := by
      have h := hfB S₀₂; rwa [hpair 0 2 (by decide)] at h
    have ha₃ : c 0 + c 3 = 0 ∨ c 0 + c 3 = 1 := by
      have h := hfB S₀₃; rwa [hpair 0 3 (by decide)] at h
    have hs1' : c 0 + c 1 + c 2 + c 3 = 1 := hs1
    rcases ha₁ with h01 | h01 <;> rcases ha₂ with h02 | h02 <;> rcases ha₃ with h03 | h03
    · right; right; right
      exact ⟨0, fin4_eq_one_sub_coord_0 hf_sum
        (by linarith) (by linarith) (by linarith) (by linarith)⟩
    · right; right; left
      exact ⟨3, fin4_eq_coord_3 hf_sum (by linarith) (by linarith) (by linarith) (by linarith)⟩
    · right; right; left
      exact ⟨2, fin4_eq_coord_2 hf_sum (by linarith) (by linarith) (by linarith) (by linarith)⟩
    · right; right; right
      exact ⟨1, fin4_eq_one_sub_coord_1 hf_sum
        (by linarith) (by linarith) (by linarith) (by linarith)⟩
    · right; right; left
      exact ⟨1, fin4_eq_coord_1 hf_sum (by linarith) (by linarith) (by linarith) (by linarith)⟩
    · right; right; right
      exact ⟨2, fin4_eq_one_sub_coord_2 hf_sum
        (by linarith) (by linarith) (by linarith) (by linarith)⟩
    · right; right; right
      exact ⟨3, fin4_eq_one_sub_coord_3 hf_sum
        (by linarith) (by linarith) (by linarith) (by linarith)⟩
    · right; right; left
      exact ⟨0, fin4_eq_coord_0 hf_sum (by linarith) (by linarith) (by linarith) (by linarith)⟩
  · right; left; funext S
    obtain ⟨S', hSS'⟩ := hcompl S
    rcases hfB S with h0 | h1 <;> rcases hfB S' with h0' | h1' <;> linarith

/-- Two-parameter extension of `johnson_dot_step` via `johnson_dot_duality`: if `J(a + b, b)` is
DOT with `a, b ≥ 2`, then `J(a' + b', b')` is DOT for all `a' ≥ a` and `b' ≥ b`. -/
theorem johnson_dot_step_both {a b a' b' : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (haa' : a ≤ a') (hbb' : b ≤ b') (hdot : IsJohnsonDOT (a + b) b) :
    IsJohnsonDOT (a' + b') b' := by
  have h1 : IsJohnsonDOT (a' + b) b :=
    johnson_dot_step_of_add_two_le hb (by omega) hdot (a' + b) (by omega)
  have h2 : IsJohnsonDOT (a' + b) a' := by
    simpa [Nat.add_sub_cancel] using johnson_dot_duality (by omega : b ≤ a' + b) h1
  have h3 : IsJohnsonDOT (a' + b') a' :=
    johnson_dot_step_of_add_two_le (by omega) (by omega) h2 (a' + b') (by omega)
  simpa [Nat.add_sub_cancel_left] using johnson_dot_duality (by omega : a' ≤ a' + b') h3

/-- Alternative deduction of Theorem A.1 (`exposition.tex:577-579`) from
`johnson_dot_four_two` and `johnson_dot_step` (via `johnson_dot_step_both`). -/
theorem johnson_dot_of_two_le_min_via_step {n k : ℕ} (hk : 2 ≤ k) (hnk : 2 ≤ n - k) :
    IsJohnsonDOT n k := by
  have h := johnson_dot_step_both (a := 2) (b := 2) (a' := n - k) (b' := k)
    (by omega) (by omega) hnk hk johnson_dot_four_two
  rwa [show n - k + k = n by omega] at h

end Papers.arxiv_2606_23465
