module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Eisenbrand, Samuel Fiorini, Lars
   Rohwedder, and Jiaye Wei, "Polyhedral extended formulations that approximate the Gomory
   closure for packing problems", arXiv:2607.09222 (v1), https://arxiv.org/abs/2607.09222.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09222.DerivationDAG

/-!
# Existence of Chvátal–Gomory Derivation DAGs for Elementary Cuts

This module proves that every elementary rank-`t` Chvátal–Gomory cut `c_ℝ ⬝ᵥ y ≤ δ` (`0 ≤ c`,
`1 ≤ δ`, witnessed by `β < δ + 1` with `c_ℝ ⬝ᵥ y ≤ β` on `iteratedCGClosure (t - 1)
(packingPolytope A)`) for `1 ≤ t`, `0 ≤ A i j ≤ 1`, and `[Nonempty m]` is represented at the root of
a rank-`t` `DerivationDAG A t`, via compactness of the active-coordinate projection, finite open
subcovers, and affine Farkas duality.

## Main declarations

- `Papers.«arxiv-2607.09222».nonzero_cut_floor_pos`
- `Papers.«arxiv-2607.09222».exists_derivationDAG_of_elementary_cg_cut`

## Source correspondence

Formalizes the existence of rank-`t` derivation DAGs for elementary Chvátal–Gomory cuts underlying
Section 3.3 (`main/sampling_distributions.tex`, lines 30–63 and
246–249, Lemma 8) of `arXiv:2607.09222v1`.
-/

public section

namespace Papers.arxiv_2607_09222

open scoped Matrix Pointwise

/-! ### Existence of derivation DAGs via compactness and Farkas duality -/

section DerivationDAGExistence

private lemma continuous_dotProduct_left {n : Type*} [Fintype n] (v : n → ℝ) :
    Continuous (fun y : n → ℝ ↦ v ⬝ᵥ y) := by
  classical
  have h : ∀ s : Finset n, Continuous (fun y : n → ℝ ↦ ∑ j ∈ s, v j * y j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert j s hj ih =>
      have hadd : Continuous (fun y : n → ℝ ↦ v j * y j + ∑ k ∈ s, v k * y k) :=
        (continuous_const.mul (continuous_apply j)).add ih
      simpa [Finset.sum_insert hj] using hadd
  exact h Finset.univ

/-- If `A i j ≤ 1` everywhere and a nonzero nonnegative integer inequality `a_ℝ ⬝ᵥ y ≤ β` is valid
on `iteratedCGClosure d (packingPolytope A)`, then `1 ≤ ⌊β⌋`. -/
theorem nonzero_cut_floor_pos {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (hA_le_one : ∀ i j, A i j ≤ 1)
    (d : ℕ) {a : n → ℤ} (ha0 : 0 ≤ a) (hane : a ≠ 0) {β : ℝ}
    (hvalid : ∀ y ∈ iteratedCGClosure d (packingPolytope A),
      (fun j ↦ (a j : ℝ)) ⬝ᵥ y ≤ β) :
    1 ≤ ⌊β⌋ := by
  classical
  have hex : ∃ j₀ : n, a j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hane (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  have hj₀_ge1 : (1 : ℝ) ≤ (a j₀ : ℝ) := by
    have h0 : (0 : ℤ) ≤ a j₀ := ha0 j₀
    have h1 : (1 : ℤ) ≤ a j₀ := by omega
    exact_mod_cast h1
  let e₀ : n → ℝ := Pi.single j₀ 1
  have he₀_hull : e₀ ∈ integerHull (packingPolytope A) :=
    single_mem_integerHull_packingPolytope_of_le_one (fun i ↦ hA_le_one i j₀)
      (Pi.single_eq_same j₀ 1) (fun k hkj ↦ Pi.single_eq_of_ne hkj 1)
  have he₀_cg : e₀ ∈ iteratedCGClosure d (packingPolytope A) :=
    integerHull_subset_iteratedCGClosure d (convex_packingPolytope A) he₀_hull
  have hdot : (fun j ↦ (a j : ℝ)) ⬝ᵥ e₀ = (a j₀ : ℝ) := by
    simp only [e₀, dotProduct]
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j₀))
  have hle_β : (1 : ℝ) ≤ β := hj₀_ge1.trans (hdot ▸ hvalid e₀ he₀_cg)
  exact Int.le_floor.mpr (by exact_mod_cast hle_β)

private lemma finite_cuts_cover_of_isCompact {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (hA_nonneg : ∀ i j, 0 ≤ A i j) (hA_le_one : ∀ i j, A i j ≤ 1)
    (hcomp : IsCompact (packingPolytope A)) (d : ℕ) {U : Set (n → ℝ)}
    (hU_open : IsOpen U) (hsub : iteratedCGClosure d (packingPolytope A) ⊆ U) :
    ∃ (r : ℕ) (rk : Fin r → ℕ) (a : Fin r → (n → ℤ)) (η : Fin r → ℤ) (βs : Fin r → ℝ),
      (∀ k, 1 ≤ rk k ∧ rk k ≤ d) ∧
      (∀ k, 0 ≤ a k) ∧
      (∀ k, 1 ≤ η k) ∧
      (∀ k, βs k < (η k : ℝ) + 1) ∧
      (∀ k, ∀ y ∈ iteratedCGClosure (rk k - 1) (packingPolytope A),
        (fun j ↦ (a k j : ℝ)) ⬝ᵥ y ≤ βs k) ∧
      (∀ x ∈ packingPolytope A,
        (∀ k, (fun j ↦ (a k j : ℝ)) ⬝ᵥ x ≤ (η k : ℝ)) → x ∈ U) := by
  classical
  induction d generalizing U with
  | zero =>
    rw [iteratedCGClosure_zero] at hsub
    exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
      fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0,
      fun k ↦ k.elim0, fun k ↦ k.elim0, fun x hx _ ↦ hsub hx⟩
  | succ d ih =>
    let S : Set (n → ℝ) := iteratedCGClosure d (packingPolytope A)
    have hS_closed : IsClosed S := isClosed_iteratedCGClosure d (isClosed_packingPolytope A)
    have hS_comp : IsCompact S := hcomp.of_isClosed_subset hS_closed iteratedCGClosure_subset
    have hS_nonneg : S ⊆ {x | 0 ≤ x} :=
      iteratedCGClosure_subset.trans fun _ hy ↦ (mem_packingPolytope_iff.mp hy).1
    have hS_down : IsDownwardMonotone S :=
      isDownwardMonotone_iteratedCGClosure
        (fun _ hy ↦ (mem_packingPolytope_iff.mp hy).1)
        (isDownwardMonotone_packingPolytope hA_nonneg) d
    have h0S : (0 : n → ℝ) ∈ S :=
      integerHull_subset_iteratedCGClosure d (convex_packingPolytope A)
        (inter_intPoints_subset_integerHull _ ⟨zero_mem_packingPolytope A, zero_mem_intPoints⟩)
    have hcut_pt (x : {x : n → ℝ // x ∈ S \ U}) :
        ∃ (ax : n → ℤ) (ηx : ℤ) (βx : ℝ), 0 ≤ ax ∧ 1 ≤ ηx ∧ βx < (ηx : ℝ) + 1 ∧
          (∀ y ∈ S, (fun j ↦ (ax j : ℝ)) ⬝ᵥ y ≤ βx) ∧
          (ηx : ℝ) < (fun j ↦ (ax j : ℝ)) ⬝ᵥ x.1 := by
      have hx_not : x.1 ∉ elemCGClosure S := fun hm ↦
        x.2.2 (hsub ((iteratedCGClosure_succ' d (packingPolytope A)).symm ▸ hm))
      rw [mem_elemCGClosure_iff_nonneg_int hS_nonneg hS_down] at hx_not
      push Not at hx_not
      obtain ⟨ax, βx, hax0, hβvalid, hlt⟩ := hx_not x.2.1
      have hax_ne : ax ≠ 0 := by
        intro h0
        have hβ0 : 0 ≤ βx := by simpa [h0] using hβvalid 0 h0S
        have hfl0 : (0 : ℝ) ≤ (⌊βx⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hβ0
        have hdot0 : (fun j ↦ (ax j : ℝ)) ⬝ᵥ x.1 = 0 := by simp [h0, dotProduct]
        linarith
      exact ⟨ax, ⌊βx⌋, βx, hax0, nonzero_cut_floor_pos hA_le_one d hax0 hax_ne hβvalid,
        Int.lt_floor_add_one βx, hβvalid, hlt⟩
    choose ax ηx βx hax0 hηx1 hβlt hβvalid hηlt using hcut_pt
    let W : Option {x : n → ℝ // x ∈ S \ U} → Set (n → ℝ)
      | none => U
      | some x => {y : n → ℝ | (ηx x : ℝ) < (fun j ↦ (ax x j : ℝ)) ⬝ᵥ y}
    have hW_open : ∀ i, IsOpen (W i) := by
      rintro (⟨⟩ | x)
      · exact hU_open
      · exact isOpen_lt continuous_const (continuous_dotProduct_left _)
    have hS_cov : S ⊆ ⋃ i, W i := by
      intro x hx
      by_cases hxU : x ∈ U
      · exact Set.mem_iUnion.mpr ⟨none, hxU⟩
      · exact Set.mem_iUnion.mpr ⟨some ⟨x, hx, hxU⟩, hηlt ⟨x, hx, hxU⟩⟩
    obtain ⟨tfin, htfin⟩ := hS_comp.elim_finite_subcover W hW_open hS_cov
    let tSome := tfin.filter fun o ↦ o.isSome = true
    let eSome : Fin (Fintype.card tSome) ≃ tSome := (Fintype.equivFin tSome).symm
    let getPt : Fin (Fintype.card tSome) → {x : n → ℝ // x ∈ S \ U} := fun k ↦
      Option.get (eSome k).1 (Finset.mem_filter.mp (eSome k).2).2
    let U' : Set (n → ℝ) := U ∪ ⋃ k : Fin (Fintype.card tSome),
      {y : n → ℝ | (ηx (getPt k) : ℝ) < (fun j ↦ (ax (getPt k) j : ℝ)) ⬝ᵥ y}
    have hU'_open : IsOpen U' := hU_open.union (isOpen_iUnion fun k ↦
      isOpen_lt continuous_const (continuous_dotProduct_left _))
    have hS_sub_U' : S ⊆ U' := by
      intro x hx
      obtain ⟨i, hit, hxi⟩ := Set.mem_iUnion₂.mp (htfin hx)
      cases i with
      | none => exact Or.inl hxi
      | some p =>
        have hmem : (some p : Option {x : n → ℝ // x ∈ S \ U}) ∈ tSome :=
          Finset.mem_filter.mpr ⟨hit, rfl⟩
        refine Or.inr (Set.mem_iUnion.mpr ⟨eSome.symm ⟨some p, hmem⟩, ?_⟩)
        have hpt : getPt (eSome.symm ⟨some p, hmem⟩) = p := by
          simp [getPt]
        dsimp only [W] at hxi
        simpa [hpt] using hxi
    obtain ⟨r₂, rk₂, a₂, η₂, β₂, hrk₂, ha₂0, hη₂1, hβ₂lt, hβ₂valid, hU'cover⟩ :=
      ih hU'_open hS_sub_U'
    refine ⟨r₂ + Fintype.card tSome, Fin.append rk₂ (fun _ ↦ d + 1),
      Fin.append a₂ (fun k ↦ ax (getPt k)), Fin.append η₂ (fun k ↦ ηx (getPt k)),
      Fin.append β₂ (fun k ↦ βx (getPt k)), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
      · rw [Fin.append_left]; exact ⟨(hrk₂ i).1, (hrk₂ i).2.trans (Nat.le_succ d)⟩
      · rw [Fin.append_right]; exact ⟨Nat.succ_pos d, le_rfl⟩
    · intro k
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
      · rw [Fin.append_left]; exact ha₂0 i
      · rw [Fin.append_right]; exact hax0 (getPt i)
    · intro k
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
      · rw [Fin.append_left]; exact hη₂1 i
      · rw [Fin.append_right]; exact hηx1 (getPt i)
    · intro k
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
      · simp only [Fin.append_left]; exact hβ₂lt i
      · simp only [Fin.append_right]; exact hβlt (getPt i)
    · intro k
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
      · intro y hy
        simp only [Fin.append_left] at hy ⊢
        exact hβ₂valid i y hy
      · intro y hy
        simp only [Fin.append_right, Nat.add_sub_cancel] at hy ⊢
        exact hβvalid (getPt i) y hy
    · intro x hxP hcuts
      have hxU' : x ∈ U' := hU'cover x hxP fun i ↦ by
        simpa using hcuts (Fin.castAdd (Fintype.card tSome) i)
      rcases hxU' with hxU | hxUnion
      · exact hxU
      · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxUnion
        have hle := hcuts (Fin.natAdd r₂ k)
        simp only [Fin.append_right] at hle
        exact False.elim (not_lt_of_ge hle hxk)

private lemma farkas_step_of_isCompact {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hA_nonneg : ∀ i j, 0 ≤ A i j) (hA_le_one : ∀ i j, A i j ≤ 1)
    (hcomp : IsCompact (packingPolytope A)) (d : ℕ)
    {c : n → ℤ} {δ : ℤ} {β : ℝ} (hβ_lt : β < (δ : ℝ) + 1)
    (hvalid : ∀ y ∈ iteratedCGClosure d (packingPolytope A),
      (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ β) :
    ∃ (r : ℕ) (rk : Fin r → ℕ) (a : Fin r → (n → ℤ)) (η : Fin r → ℤ) (βs : Fin r → ℝ)
      (lam : m → ℝ) (μ : Fin r → ℝ),
      (∀ k, 1 ≤ rk k ∧ rk k ≤ d) ∧
      (∀ k, 0 ≤ a k) ∧
      (∀ k, 1 ≤ η k) ∧
      (∀ k, βs k < (η k : ℝ) + 1) ∧
      (∀ k, ∀ y ∈ iteratedCGClosure (rk k - 1) (packingPolytope A),
        (fun j ↦ (a k j : ℝ)) ⬝ᵥ y ≤ βs k) ∧
      (0 ≤ lam) ∧
      (0 ≤ μ) ∧
      (∀ j : n, (c j : ℝ) ≤ ∑ i : m, lam i * A i j + ∑ k : Fin r, μ k * (a k j : ℝ)) ∧
      (∑ i : m, lam i + ∑ k : Fin r, μ k * (η k : ℝ) < (δ : ℝ) + 1) := by
  classical
  let β' : ℝ := (β + ((δ : ℝ) + 1)) / 2
  have hβ_lt' : β < β' := by dsimp only [β']; linarith
  have hβ'_lt : β' < (δ : ℝ) + 1 := by dsimp only [β']; linarith
  let U : Set (n → ℝ) := {x : n → ℝ | (fun j ↦ (c j : ℝ)) ⬝ᵥ x < β'}
  have hU_open : IsOpen U := isOpen_lt (continuous_dotProduct_left _) continuous_const
  have hsub : iteratedCGClosure d (packingPolytope A) ⊆ U := fun y hy ↦
    (hvalid y hy).trans_lt hβ_lt'
  obtain ⟨r, rk, a, η, βs, hrk, ha0, hη1, hβslt, hβsvalid, hcover⟩ :=
    finite_cuts_cover_of_isCompact hA_nonneg hA_le_one hcomp d hU_open hsub
  let B : Matrix ((m ⊕ Fin r) ⊕ n) n ℝ :=
    Matrix.of fun row col ↦
      match row with
      | Sum.inl (Sum.inl i) => A i col
      | Sum.inl (Sum.inr k) => (a k col : ℝ)
      | Sum.inr j => if col = j then -1 else 0
  let rhs : (m ⊕ Fin r) ⊕ n → ℝ :=
    Sum.elim (Sum.elim (fun _ ↦ 1) (fun k ↦ (η k : ℝ))) (fun _ ↦ 0)
  have hB_feas : ∃ y : n → ℝ, B *ᵥ y ≤ rhs := by
    refine ⟨0, fun row ↦ ?_⟩
    rcases row with (i | k) | j
    · simp [B, rhs, Matrix.mulVec]
    · simp only [B, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply,
        mul_zero, Finset.sum_const_zero, Sum.elim_inl, Sum.elim_inr]
      have : (1 : ℝ) ≤ (η k : ℝ) := by exact_mod_cast hη1 k
      linarith
    · simp [B, rhs, Matrix.mulVec]
  have hB_valid : ∀ y : n → ℝ, B *ᵥ y ≤ rhs → (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ β' := by
    intro y hy
    have hy0 : 0 ≤ y := fun j ↦ by
      have hyj := hy (Sum.inr j)
      simp only [B, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr] at hyj
      rw [Finset.sum_eq_single j] at hyj
      · simp only [↓reduceIte, neg_mul, one_mul] at hyj
        change 0 ≤ y j; linarith
      · intro l _ hlj; simp [hlj]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    have hyP : y ∈ packingPolytope A := ⟨hy0, fun i ↦ hy (Sum.inl (Sum.inl i))⟩
    have hyCuts : ∀ k : Fin r, (fun j ↦ (a k j : ℝ)) ⬝ᵥ y ≤ (η k : ℝ) :=
      fun k ↦ hy (Sum.inl (Sum.inr k))
    exact (hcover y hyP hyCuts).le
  obtain ⟨w, hw0, hBw, hwrhs⟩ := (B.farkas_affine hB_feas (fun j ↦ (c j : ℝ)) β').mp hB_valid
  refine ⟨r, rk, a, η, βs, fun i ↦ w (Sum.inl (Sum.inl i)), fun k ↦ w (Sum.inl (Sum.inr k)),
    hrk, ha0, hη1, hβslt, hβsvalid, fun i ↦ hw0 _, fun k ↦ hw0 _, fun j ↦ ?_, ?_⟩
  · have hj := congrFun hBw j
    simp only [B, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type] at hj
    have hinr : (∑ l : n, (if j = l then (-1 : ℝ) else 0) * w (Sum.inr l)) = -w (Sum.inr j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [Ne.symm hlj]
      · intro hj_mem; exact False.elim (hj_mem (Finset.mem_univ j))
    have hwinr : 0 ≤ w (Sum.inr j) := hw0 (Sum.inr j)
    have hcomm1 : (∑ i : m, w (Sum.inl (Sum.inl i)) * A i j) =
        ∑ i : m, A i j * w (Sum.inl (Sum.inl i)) :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hcomm2 : (∑ k : Fin r, w (Sum.inl (Sum.inr k)) * (a k j : ℝ)) =
        ∑ k : Fin r, (a k j : ℝ) * w (Sum.inl (Sum.inr k)) :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    linarith [hj, hinr, hwinr, hcomm1, hcomm2]
  · have hw_le : ∑ i : m, w (Sum.inl (Sum.inl i)) +
        ∑ k : Fin r, w (Sum.inl (Sum.inr k)) * (η k : ℝ) ≤ β' := by
      have hn : 0 ≤ ∑ j : n, (0 : ℝ) * w (Sum.inr j) := by simp
      have hdot : w ⬝ᵥ rhs = (∑ i : m, w (Sum.inl (Sum.inl i))) +
          (∑ k : Fin r, w (Sum.inl (Sum.inr k)) * (η k : ℝ)) := by
        simp [rhs, dotProduct, Fintype.sum_sum_type]
      linarith [hwrhs, hdot]
    exact hw_le.trans_lt hβ'_lt

universe u v w in
private lemma exists_derivationDAG_of_isCompact {m : Type u} {n : Type v} [Fintype m] [Fintype n]
    [Nonempty m] {A : Matrix m n ℝ} (hA_nonneg : ∀ i j, 0 ≤ A i j) (hA_le_one : ∀ i j, A i j ≤ 1)
    (hcomp : IsCompact (packingPolytope A)) :
    ∀ t : ℕ, 1 ≤ t → ∀ {c : n → ℤ} {δ : ℤ} {β : ℝ}, 0 ≤ c → 1 ≤ δ → β < (δ : ℝ) + 1 →
      (∀ y ∈ iteratedCGClosure (t - 1) (packingPolytope A),
        (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ β) →
      ∃ D : DerivationDAG.{u, v, w} A t, D.c D.root = c ∧ D.δ D.root = δ := by
  classical
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht c δ β hc hδ hβ_lt hvalid
    obtain ⟨r, rk, a, η, βs, lam, μ, hrk, ha0, hη1, hβslt, hβsvalid,
        hlam0, hμ0, hcomb_c, hcomb_δ⟩ :=
      farkas_step_of_isCompact hA_nonneg hA_le_one hcomp (t - 1) hβ_lt hvalid
    have hchild (k : Fin r) : ∃ Dk : DerivationDAG.{u, v, w} A (rk k),
        Dk.c Dk.root = a k ∧ Dk.δ Dk.root = η k :=
      ih (rk k) (by have := hrk k; omega) (hrk k).1 (ha0 k) (hη1 k) (hβslt k) (hβsvalid k)
    choose Dk hDk_c hDk_δ using hchild
    let em : ULift.{w} (Fin (Fintype.card m)) ≃ m := Equiv.ulift.trans (Fintype.equivFin m).symm
    let i₀ : m := Classical.arbitrary m
    let SubV : Type w := Σ k : Fin r, {v : (Dk k).V // 0 < (Dk k).rank v}
    let V : Type w := PUnit.{w + 1} ⊕ ULift.{w} (Fin (Fintype.card m)) ⊕ SubV
    let pad : ℝ := max 0 ((δ : ℝ) - ((∑ i : m, lam i) + ∑ k : Fin r, μ k * (η k : ℝ)))
    let lamF : m → ℝ := fun i ↦ lam i + if i = i₀ then pad else 0
    have hlamF_nonneg : ∀ i, 0 ≤ lamF i := fun i ↦ by
      dsimp only [lamF]; split_ifs
      · exact add_nonneg (hlam0 i) (le_max_left _ _)
      · exact add_nonneg (hlam0 i) le_rfl
    let wt : V → V → ℝ := fun u w ↦
      match u, w with
      | Sum.inl _, Sum.inr (Sum.inl p) => lamF (em p)
      | Sum.inl _, Sum.inr (Sum.inr ⟨k, v⟩) =>
          if v.1 = (Dk k).root then μ k else 0
      | Sum.inr (Sum.inr ⟨k, v⟩), Sum.inr (Sum.inl p) =>
          (Dk k).wt v.1 ((Dk k).sink (em p))
      | Sum.inr (Sum.inr ⟨k, v⟩), Sum.inr (Sum.inr ⟨k', w'⟩) =>
          if hkk : k = k' then (Dk k).wt v.1 (hkk ▸ w'.1) else 0
      | _, _ => 0
    let vrank : V → ℕ := fun u ↦
      match u with
      | Sum.inl _ => t
      | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr ⟨k, v⟩) => (Dk k).rank v.1
    let snk : m ↪ V :=
      ⟨fun i ↦ Sum.inr (Sum.inl (em.symm i)),
        fun _ _ h ↦ em.symm.injective (Sum.inl.inj (Sum.inr.inj h))⟩
    let cc : V → (n → ℤ) := fun u ↦
      match u with
      | Sum.inl _ => c
      | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr ⟨k, v⟩) => (Dk k).c v.1
    let dd : V → ℤ := fun u ↦
      match u with
      | Sum.inl _ => δ
      | Sum.inr (Sum.inl _) => 1
      | Sum.inr (Sum.inr ⟨k, v⟩) => (Dk k).δ v.1
    have hrk0_iff : ∀ u : V, vrank u = 0 ↔ u ∈ Set.range snk := by
      intro u
      rcases u with ⟨⟩ | p | ⟨k, v⟩
      · constructor
        · intro h0; dsimp only [vrank] at h0; omega
        · rintro ⟨i, hi⟩; change Sum.inr (Sum.inl (em.symm i)) = _ at hi; cases hi
      · simp only [vrank, Set.mem_range, true_iff]
        exact ⟨em p, by change Sum.inr (Sum.inl (em.symm (em p))) = _; simp⟩
      · constructor
        · intro h0; have hv := v.2; dsimp only [vrank] at h0; omega
        · rintro ⟨i, hi⟩; change Sum.inr (Sum.inl (em.symm i)) = _ at hi; cases hi
    have hchoose_snk (p : ULift.{w} (Fin (Fintype.card m)))
        (h0 : vrank (Sum.inr (Sum.inl p)) = 0) :
        Classical.choose ((hrk0_iff (Sum.inr (Sum.inl p))).mp h0) = em p := by
      have hspec := Classical.choose_spec ((hrk0_iff (Sum.inr (Sum.inl p))).mp h0)
      have h1 : em.symm (Classical.choose ((hrk0_iff (Sum.inr (Sum.inl p))).mp h0)) = p :=
        Sum.inl.inj (Sum.inr.inj hspec)
      exact (congrArg em h1).symm.trans (em.apply_symm_apply _) |>.symm
    have hlamF_sum :
        (∑ p : ULift.{w} (Fin (Fintype.card m)), lamF (em p)) = (∑ i : m, lam i) + pad := by
      rw [Fintype.sum_equiv em _ lamF fun _ ↦ rfl]
      simp [lamF, Finset.sum_add_distrib]
    have hroot_sum_δ :
        (∑ w : V, wt (Sum.inl PUnit.unit) w * (dd w : ℝ)) =
          ((∑ i : m, lam i) + ∑ k : Fin r, μ k * (η k : ℝ)) + pad := by
      simp only [V, SubV, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
        wt, dd, zero_mul, zero_add]
      have hleft :
          (∑ p : ULift.{w} (Fin (Fintype.card m)), lamF (em p) * ((1 : ℤ) : ℝ)) =
            (∑ i : m, lam i) + pad := by
        simpa using hlamF_sum
      have hright :
          (∑ x : Σ k : Fin r, {v : (Dk k).V // 0 < (Dk k).rank v},
            (if x.2.1 = (Dk x.1).root then μ x.1 else 0) * ((Dk x.1).δ x.2.1 : ℝ)) =
            ∑ k : Fin r, μ k * (η k : ℝ) := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hrt_pos : 0 < (Dk k).rank (Dk k).root := by
          rw [(Dk k).rank_root]; exact (hrk k).1
        let rtv : {v : (Dk k).V // 0 < (Dk k).rank v} := ⟨(Dk k).root, hrt_pos⟩
        rw [Finset.sum_eq_single rtv]
        · simp [rtv, hDk_δ k]
        · intro v _ hvne
          have hne : v.1 ≠ (Dk k).root := fun h ↦ hvne (Subtype.ext h)
          simp [hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ rtv))
      rw [hleft, hright]
      ring
    have hsub_sum_node {k : Fin r} (v : {v : (Dk k).V // 0 < (Dk k).rank v}) (j : n) :
        (∑ w : V, wt (Sum.inr (Sum.inr ⟨k, v⟩)) w *
          (if h0 : vrank w = 0 then A (Classical.choose ((hrk0_iff w).mp h0)) j
            else (cc w j : ℝ))) =
          ∑ z : (Dk k).V, (Dk k).wt v.1 z * (Dk k).nodeVec z j := by
      simp only [V, SubV, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
        wt, zero_mul, zero_add]
      have hleft :
          (∑ p : ULift.{w} (Fin (Fintype.card m)), (Dk k).wt v.1 ((Dk k).sink (em p)) *
            (if h0 : vrank (Sum.inr (Sum.inl p)) = 0 then
              A (Classical.choose ((hrk0_iff (Sum.inr (Sum.inl p))).mp h0)) j
            else (cc (Sum.inr (Sum.inl p)) j : ℝ))) =
            ∑ i : m, (Dk k).wt v.1 ((Dk k).sink i) * (Dk k).nodeVec ((Dk k).sink i) j := by
        rw [← Fintype.sum_equiv em
          (fun p ↦ (Dk k).wt v.1 ((Dk k).sink (em p)) * (Dk k).nodeVec ((Dk k).sink (em p)) j)
          (fun i ↦ (Dk k).wt v.1 ((Dk k).sink i) * (Dk k).nodeVec ((Dk k).sink i) j)
          (fun _ ↦ rfl)]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have h0 : vrank (Sum.inr (Sum.inl p)) = 0 := rfl
        rw [dite_eq_left h0, hchoose_snk p h0, (Dk k).nodeVec_sink]
      have hright :
          (∑ x : Σ k' : Fin r, {w' : (Dk k').V // 0 < (Dk k').rank w'},
            (if hkk : k = x.1 then (Dk k).wt v.1 (hkk ▸ x.2.1) else 0) *
              (if h0 : vrank (Sum.inr (Sum.inr x)) = 0 then
                A (Classical.choose ((hrk0_iff (Sum.inr (Sum.inr x))).mp h0)) j
              else (cc (Sum.inr (Sum.inr x)) j : ℝ))) =
            ∑ w' : {w' : (Dk k).V // 0 < (Dk k).rank w'},
              (Dk k).wt v.1 w'.1 * (Dk k).nodeVec w'.1 j := by
        have hstep :
            (∑ x : Σ k' : Fin r, {w' : (Dk k').V // 0 < (Dk k').rank w'},
              (if hkk : k = x.1 then (Dk k).wt v.1 (hkk ▸ x.2.1) else 0) *
                (if h0 : vrank (Sum.inr (Sum.inr x)) = 0 then
                  A (Classical.choose ((hrk0_iff (Sum.inr (Sum.inr x))).mp h0)) j
                else (cc (Sum.inr (Sum.inr x)) j : ℝ))) =
              ∑ x : Σ k' : Fin r, {w' : (Dk k').V // 0 < (Dk k').rank w'},
                (if hkk : k = x.1 then (Dk k).wt v.1 (hkk ▸ x.2.1) else 0) *
                  ((Dk x.1).c x.2.1 j : ℝ) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [dite_eq_right x.2.2.ne']
        rw [hstep, Fintype.sum_sigma, Finset.sum_eq_single k]
        · refine Finset.sum_congr rfl fun w' _ ↦ ?_
          rw [dite_eq_left rfl, (Dk k).nodeVec_of_rank_pos w'.2]
        · intro k' _ hkk'
          refine Finset.sum_eq_zero fun w' _ ↦ ?_
          simp [Ne.symm hkk']
        · intro hk_mem; exact False.elim (hk_mem (Finset.mem_univ k))
      rw [hleft, hright]
      let S0k : Finset (Dk k).V := Finset.univ.filter fun z : (Dk k).V ↦ (Dk k).rank z = 0
      have hpart := (Finset.sum_sdiff (Finset.subset_univ S0k)
        (f := fun z : (Dk k).V ↦ (Dk k).wt v.1 z * (Dk k).nodeVec z j)).symm
      conv_rhs => rw [hpart, add_comm]
      congr 1
      · refine Finset.sum_bij (fun i _ ↦ (Dk k).sink i) (fun i _ ↦ ?_)
          (fun _ _ _ _ h ↦ (Dk k).sink.injective h) (fun z hz ↦ ?_) (fun _ _ ↦ rfl)
        · simp [S0k, ((Dk k).rank_eq_zero_iff _).mpr ⟨i, rfl⟩]
        · have hz0 : (Dk k).rank z = 0 := (Finset.mem_filter.mp hz).2
          obtain ⟨i, rfl⟩ := ((Dk k).rank_eq_zero_iff z).mp hz0
          exact ⟨i, Finset.mem_univ _, rfl⟩
      · refine Finset.sum_bij (fun w' _ ↦ w'.1) (fun w' _ ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun z hz ↦ ?_) (fun _ _ ↦ rfl)
        · simp [S0k, w'.2.ne']
        · have hnz : (Dk k).rank z ≠ 0 := by simpa [S0k] using hz
          exact ⟨⟨z, Nat.pos_of_ne_zero hnz⟩, Finset.mem_univ _, rfl⟩
    have hsub_sum_δ {k : Fin r} (v : {v : (Dk k).V // 0 < (Dk k).rank v}) :
        (∑ w : V, wt (Sum.inr (Sum.inr ⟨k, v⟩)) w * (dd w : ℝ)) =
          ∑ z : (Dk k).V, (Dk k).wt v.1 z * ((Dk k).δ z : ℝ) := by
      simp only [V, SubV, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
        wt, dd, zero_mul, zero_add]
      have hleft :
          (∑ p : ULift.{w} (Fin (Fintype.card m)),
            (Dk k).wt v.1 ((Dk k).sink (em p)) * ((1 : ℤ) : ℝ)) =
            ∑ i : m, (Dk k).wt v.1 ((Dk k).sink i) * ((Dk k).δ ((Dk k).sink i) : ℝ) := by
        rw [← Fintype.sum_equiv em
          (fun p ↦ (Dk k).wt v.1 ((Dk k).sink (em p)) *
            ((Dk k).δ ((Dk k).sink (em p)) : ℝ))
          (fun i ↦ (Dk k).wt v.1 ((Dk k).sink i) * ((Dk k).δ ((Dk k).sink i) : ℝ))
          (fun _ ↦ rfl)]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [(Dk k).δ_sink (em p)]
      have hright :
          (∑ x : Σ k' : Fin r, {w' : (Dk k').V // 0 < (Dk k').rank w'},
            (if hkk : k = x.1 then (Dk k).wt v.1 (hkk ▸ x.2.1) else 0) *
              ((Dk x.1).δ x.2.1 : ℝ)) =
            ∑ w' : {w' : (Dk k).V // 0 < (Dk k).rank w'},
              (Dk k).wt v.1 w'.1 * ((Dk k).δ w'.1 : ℝ) := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single k]
        · refine Finset.sum_congr rfl fun w' _ ↦ ?_
          rw [dite_eq_left rfl]
        · intro k' _ hkk'
          refine Finset.sum_eq_zero fun w' _ ↦ ?_
          simp [Ne.symm hkk']
        · intro hk_mem; exact False.elim (hk_mem (Finset.mem_univ k))
      rw [hleft, hright]
      let S0k : Finset (Dk k).V := Finset.univ.filter fun z : (Dk k).V ↦ (Dk k).rank z = 0
      have hpart := (Finset.sum_sdiff (Finset.subset_univ S0k)
        (f := fun z : (Dk k).V ↦ (Dk k).wt v.1 z * ((Dk k).δ z : ℝ))).symm
      conv_rhs => rw [hpart, add_comm]
      congr 1
      · refine Finset.sum_bij (fun i _ ↦ (Dk k).sink i) (fun i _ ↦ ?_)
          (fun _ _ _ _ h ↦ (Dk k).sink.injective h) (fun z hz ↦ ?_) (fun _ _ ↦ rfl)
        · simp [S0k, ((Dk k).rank_eq_zero_iff _).mpr ⟨i, rfl⟩]
        · have hz0 : (Dk k).rank z = 0 := (Finset.mem_filter.mp hz).2
          obtain ⟨i, rfl⟩ := ((Dk k).rank_eq_zero_iff z).mp hz0
          exact ⟨i, Finset.mem_univ _, rfl⟩
      · refine Finset.sum_bij (fun w' _ ↦ w'.1) (fun w' _ ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun z hz ↦ ?_) (fun _ _ ↦ rfl)
        · simp [S0k, w'.2.ne']
        · have hnz : (Dk k).rank z ≠ 0 := by simpa [S0k] using hz
          exact ⟨⟨z, Nat.pos_of_ne_zero hnz⟩, Finset.mem_univ _, rfl⟩
    refine ⟨
      { V := V
        wt := wt
        rank := vrank
        sink := snk
        root := Sum.inl PUnit.unit
        c := cc
        δ := dd
        wt_nonneg := fun u w ↦ by
          rcases u with ⟨⟩ | p | ⟨k, v⟩ <;> rcases w with ⟨⟩ | p' | ⟨k', w'⟩ <;>
            dsimp only [wt]
          all_goals try exact le_rfl
          · exact hlamF_nonneg (em p')
          · split_ifs
            · exact hμ0 k'
            · exact le_rfl
          · exact (Dk k).wt_nonneg v.1 ((Dk k).sink (em p'))
          · split_ifs with hkk
            · subst hkk; exact (Dk k).wt_nonneg v.1 w'.1
            · exact le_rfl
        rank_lt_of_wt_pos := fun {u w} h ↦ by
          rcases u with ⟨⟩ | p | ⟨k, v⟩ <;> rcases w with ⟨⟩ | p' | ⟨k', w'⟩ <;>
            dsimp only [wt, vrank] at h ⊢
          all_goals try exact False.elim (lt_irrefl 0 h)
          · exact ht
          · have := (Dk k').rank_le w'.1
            have := (hrk k').2
            omega
          · exact v.2
          · split_ifs at h with hkk
            · subst hkk; exact (Dk k).rank_lt_of_wt_pos h
            · exact False.elim (lt_irrefl 0 h)
        rank_le := fun u ↦ by
          rcases u with ⟨⟩ | p | ⟨k, v⟩ <;> dsimp only [vrank]
          · exact le_rfl
          · exact Nat.zero_le _
          · have := (Dk k).rank_le v.1
            have := (hrk k).2
            omega
        rank_eq_zero_iff := hrk0_iff
        rank_root := rfl
        c_nonneg := fun u ↦ by
          rcases u with ⟨⟩ | p | ⟨k, v⟩ <;> dsimp only [cc]
          · exact hc
          · exact le_rfl
          · exact (Dk k).c_nonneg v.1
        δ_pos := fun u ↦ by
          rcases u with ⟨⟩ | p | ⟨k, v⟩ <;> dsimp only [dd]
          · exact hδ
          · exact le_rfl
          · exact (Dk k).δ_pos v.1
        δ_sink := fun _ ↦ rfl
        c_step := fun {v} hv j ↦ by
          rcases v with ⟨⟩ | p | ⟨k, v⟩
          · simp only [V, SubV, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
              wt, cc, zero_mul, zero_add]
            have hleft :
                (∑ p : ULift.{w} (Fin (Fintype.card m)), lamF (em p) *
                  (if h0 : vrank (Sum.inr (Sum.inl p)) = 0 then
                    A (Classical.choose ((hrk0_iff (Sum.inr (Sum.inl p))).mp h0)) j
                  else (cc (Sum.inr (Sum.inl p)) j : ℝ))) =
                  ∑ i : m, lamF i * A i j := by
              rw [← Fintype.sum_equiv em (fun p ↦ lamF (em p) * A (em p) j)
                (fun i ↦ lamF i * A i j) fun _ ↦ rfl]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              have h0 : vrank (Sum.inr (Sum.inl p)) = 0 := rfl
              rw [dite_eq_left h0, hchoose_snk p h0]
            have hright :
                (∑ x : Σ k : Fin r, {v : (Dk k).V // 0 < (Dk k).rank v},
                  (if x.2.1 = (Dk x.1).root then μ x.1 else 0) *
                    (if h0 : vrank (Sum.inr (Sum.inr x)) = 0 then
                      A (Classical.choose ((hrk0_iff (Sum.inr (Sum.inr x))).mp h0)) j
                    else (cc (Sum.inr (Sum.inr x)) j : ℝ))) =
                  ∑ k : Fin r, μ k * (a k j : ℝ) := by
              have hstep :
                  (∑ x : Σ k : Fin r, {v : (Dk k).V // 0 < (Dk k).rank v},
                    (if x.2.1 = (Dk x.1).root then μ x.1 else 0) *
                      (if h0 : vrank (Sum.inr (Sum.inr x)) = 0 then
                        A (Classical.choose ((hrk0_iff (Sum.inr (Sum.inr x))).mp h0)) j
                      else (cc (Sum.inr (Sum.inr x)) j : ℝ))) =
                    ∑ x : Σ k : Fin r, {v : (Dk k).V // 0 < (Dk k).rank v},
                      (if x.2.1 = (Dk x.1).root then μ x.1 else 0) *
                        ((Dk x.1).c x.2.1 j : ℝ) := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [dite_eq_right x.2.2.ne']
              rw [hstep, Fintype.sum_sigma]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hrt_pos : 0 < (Dk k).rank (Dk k).root := by
                rw [(Dk k).rank_root]; exact (hrk k).1
              let rtv : {v : (Dk k).V // 0 < (Dk k).rank v} := ⟨(Dk k).root, hrt_pos⟩
              rw [Finset.sum_eq_single rtv]
              · simp [rtv, hDk_c k]
              · intro v _ hvne
                have hne : v.1 ≠ (Dk k).root := fun h ↦ hvne (Subtype.ext h)
                simp [hne]
              · intro hmem; exact False.elim (hmem (Finset.mem_univ rtv))
            rw [hleft, hright]
            refine (hcomb_c j).trans (add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) le_rfl)
            refine mul_le_mul_of_nonneg_right ?_ (hA_nonneg i j)
            dsimp only [lamF]; split_ifs
            · linarith [le_max_left (0 : ℝ)
                ((δ : ℝ) - ((∑ l : m, lam l) + ∑ k : Fin r, μ k * (η k : ℝ)))]
            · linarith
          · simp [vrank] at hv
          · rw [hsub_sum_node v j]
            exact (Dk k).c_le_sum_nodeVec v.2 j
        δ_step := fun {v} hv ↦ by
          rcases v with ⟨⟩ | p | ⟨k, v⟩
          · rw [hroot_sum_δ]
            symm
            rw [Int.floor_eq_iff]
            refine ⟨?_, ?_⟩
            · dsimp only [pad]
              linarith [le_max_right (0 : ℝ)
                ((δ : ℝ) - ((∑ i : m, lam i) + ∑ k : Fin r, μ k * (η k : ℝ)))]
            · dsimp only [pad]
              by_cases hle :
                  (δ : ℝ) - ((∑ i : m, lam i) + ∑ k : Fin r, μ k * (η k : ℝ)) ≤ 0
              · rw [max_eq_left hle]; linarith
              · push Not at hle
                rw [max_eq_right hle.le]; linarith
          · simp [vrank] at hv
          · rw [hsub_sum_δ v]
            exact (Dk k).δ_step v.2 }, rfl, rfl⟩

private lemma zeroExtend_mem_iteratedCGClosure {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {P : Set n} [DecidablePred (· ∈ P)]
    (hzero : ∀ j ∉ P, ∀ i : m, A i j = 0) (t : ℕ) (y : P → ℝ)
    (hy : y ∈ iteratedCGClosure t (packingPolytope (fun i (j : P) ↦ A i j.1))) :
    (fun j : n ↦ if hj : j ∈ P then y ⟨j, hj⟩ else 0) ∈
      iteratedCGClosure t (packingPolytope A) := by
  induction t generalizing y with
  | zero =>
    rcases mem_packingPolytope_iff.mp hy with ⟨hy0, hAy⟩
    refine mem_packingPolytope_iff.mpr ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · dsimp only; split_ifs with hj
      · exact hy0 ⟨j, hj⟩
      · exact le_rfl
    · have hmul :
          (A *ᵥ fun j : n ↦ if hj : j ∈ P then y ⟨j, hj⟩ else 0) i =
            ((fun i (j : P) ↦ A i j.1) *ᵥ y) i := by
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset n) (· ∈ P)]
        have hnot : (∑ j ∈ Finset.univ.filter (fun j ↦ ¬ j ∈ P),
            A i j * (if hj : j ∈ P then y ⟨j, hj⟩ else 0)) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hnj : j ∉ P := (Finset.mem_filter.mp hj).2
          simp [hnj, hzero j hnj i]
        rw [hnot, add_zero]
        refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Subtype.eta j j.2⟩)
          (fun j hj ↦ ?_)
        have hjp : j ∈ P := (Finset.mem_filter.mp hj).2
        simp [dite_eq_left hjp]
      exact hmul ▸ hAy i
  | succ t ih =>
    rw [iteratedCGClosure_succ'] at hy ⊢
    rcases mem_elemCGClosure_iff.mp hy with ⟨hyt, hcut⟩
    refine mem_elemCGClosure_iff.mpr ⟨ih y hyt, fun c β hvalid ↦ ?_⟩
    let c' : P → ℤ := fun j ↦ c j.1
    have hdot_eq (z : P → ℝ) :
        (fun j : P ↦ (c' j : ℝ)) ⬝ᵥ z =
          (fun j : n ↦ (c j : ℝ)) ⬝ᵥ (fun j : n ↦ if hj : j ∈ P then z ⟨j, hj⟩ else 0) := by
      simp only [dotProduct, c']
      symm
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset n) (· ∈ P)]
      have hnot : (∑ j ∈ Finset.univ.filter (fun j ↦ ¬ j ∈ P),
          (c j : ℝ) * (if hj : j ∈ P then z ⟨j, hj⟩ else 0)) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hnj : j ∉ P := (Finset.mem_filter.mp hj).2
        simp [hnj]
      rw [hnot, add_zero]
      refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Subtype.eta j j.2⟩)
        (fun j hj ↦ ?_)
      have hjp : j ∈ P := (Finset.mem_filter.mp hj).2
      simp [dite_eq_left hjp]
    rw [← hdot_eq y]
    refine hcut c' β fun z hz ↦ ?_
    rw [hdot_eq z]
    exact hvalid _ (ih z hz)

universe u v w in
/-- **Existence of a rank-`t` derivation DAG for an elementary rank-`t` CG cut.** For any matrix
`A : Matrix m n ℝ` (`[Nonempty m]`) with `0 ≤ A i j ≤ 1`, any `1 ≤ t`, and any elementary
rank-`t` CG cut `(c, δ)` (`0 ≤ c`, `1 ≤ δ`) witnessed by `β < (δ : ℝ) + 1` with `c_ℝ ⬝ᵥ y ≤ β` on
`iteratedCGClosure (t - 1) (packingPolytope A)`, there exists a rank-`t`
`DerivationDAG.{u, v, w} A t` whose root represents `(c, δ)`. -/
theorem exists_derivationDAG_of_elementary_cg_cut {m : Type u} {n : Type v} [Fintype m] [Fintype n]
    [Nonempty m] {A : Matrix m n ℝ} (hA_nonneg : ∀ i j, 0 ≤ A i j) (hA_le_one : ∀ i j, A i j ≤ 1)
    {t : ℕ} (ht : 1 ≤ t) {c : n → ℤ} (hc : 0 ≤ c) {δ : ℤ} (hδ : 1 ≤ δ) {β : ℝ}
    (hβ_lt : β < (δ : ℝ) + 1)
    (hvalid : ∀ y ∈ iteratedCGClosure (t - 1) (packingPolytope A),
      (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ β) :
    ∃ D : DerivationDAG.{u, v, w} A t, D.c D.root = c ∧ D.δ D.root = δ := by
  classical
  let P : Set n := {j : n | ∃ i : m, 0 < A i j}
  have hzero : ∀ j ∉ P, ∀ i : m, A i j = 0 := by
    intro j hj i
    by_contra hne
    exact hj ⟨i, lt_of_le_of_ne (hA_nonneg i j) (Ne.symm hne)⟩
  have hc_zero_outside : ∀ j ∉ P, c j = 0 := by
    intro j hj
    by_contra hne
    have hcj0 : 0 ≤ c j := hc j
    have hcj1 : (1 : ℝ) ≤ (c j : ℝ) := by
      have : 1 ≤ c j := by omega
      exact_mod_cast this
    let v : n → ℝ := ((δ : ℝ) + 1) • Pi.single j 1
    have hv_mem : v ∈ packingPolytope A := by
      refine mem_packingPolytope_iff.mpr ⟨fun k ↦ ?_, fun i ↦ ?_⟩
      · dsimp only [v, Pi.smul_apply, smul_eq_mul]
        by_cases hkj : k = j
        · subst hkj; simp; linarith [(by exact_mod_cast hδ : (1 : ℝ) ≤ (δ : ℝ))]
        · simp [hkj]
      · simp only [v, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · simp [hzero j hj i]
        · intro k _ hkj; simp [hkj]
        · intro hjm; exact False.elim (hjm (Finset.mem_univ j))
    have hv_int : v ∈ intPoints n := mem_intPoints_iff.mpr fun k ↦ by
      dsimp only [v, Pi.smul_apply, smul_eq_mul]
      by_cases hkj : k = j
      · subst hkj; exact ⟨δ + 1, by simp⟩
      · exact ⟨0, by simp [hkj]⟩
    have hv_cg : v ∈ iteratedCGClosure (t - 1) (packingPolytope A) :=
      integerHull_subset_iteratedCGClosure (t - 1) (convex_packingPolytope A)
        (inter_intPoints_subset_integerHull _ ⟨hv_mem, hv_int⟩)
    have hdot : (fun k ↦ (c k : ℝ)) ⬝ᵥ v = (c j : ℝ) * ((δ : ℝ) + 1) := by
      simp only [v, dotProduct, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hjm; exact False.elim (hjm (Finset.mem_univ j))
    have hle := hvalid v hv_cg
    rw [hdot] at hle
    nlinarith [(by exact_mod_cast hδ : (1 : ℝ) ≤ (δ : ℝ))]
  let A' : Matrix m P ℝ := fun i j ↦ A i j.1
  have hrow_pos (j : P) : ∃ i : m, 0 < A' i j := j.2
  choose i_of hi_pos using hrow_pos
  have hcomp' : IsCompact (packingPolytope A') := by
    let ub : P → ℝ := fun j ↦ (A' (i_of j) j)⁻¹
    have hsub : packingPolytope A' ⊆ Set.Icc 0 ub := by
      rintro y ⟨hy0, hAy⟩
      refine ⟨hy0, fun j ↦ ?_⟩
      have hrow : ∑ k : P, A' (i_of j) k * y k ≤ 1 := hAy (i_of j)
      have h1 : A' (i_of j) j * y j ≤ 1 :=
        (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hA_nonneg (i_of j) k.1) (hy0 k))
          (Finset.mem_univ j)).trans hrow
      have hposj := hi_pos j
      dsimp only [ub]
      rw [inv_eq_one_div, le_div_iff₀ hposj]
      linarith
    have hbox : IsCompact (Set.Icc (0 : P → ℝ) ub) := by
      have hpi : Set.Icc (0 : P → ℝ) ub = Set.univ.pi fun j ↦ Set.Icc (0 : ℝ) (ub j) := by
        ext x; simp [Set.mem_Icc, Pi.le_def]
      rw [hpi]
      exact isCompact_univ_pi fun _ ↦ isCompact_Icc
    exact hbox.of_isClosed_subset (isClosed_packingPolytope A') hsub
  let c' : P → ℤ := fun j ↦ c j.1
  have hvalid' : ∀ y ∈ iteratedCGClosure (t - 1) (packingPolytope A'),
      (fun j ↦ (c' j : ℝ)) ⬝ᵥ y ≤ β := by
    intro y hy
    have hext := zeroExtend_mem_iteratedCGClosure hzero (t - 1) y hy
    have hdot : (fun j : P ↦ (c' j : ℝ)) ⬝ᵥ y =
        (fun j : n ↦ (c j : ℝ)) ⬝ᵥ (fun j : n ↦ if hj : j ∈ P then y ⟨j, hj⟩ else 0) := by
      simp only [dotProduct, c']
      symm
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset n) (· ∈ P)]
      have hnot : (∑ j ∈ Finset.univ.filter (fun j ↦ ¬ j ∈ P),
          (c j : ℝ) * (if hj : j ∈ P then y ⟨j, hj⟩ else 0)) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hnj : j ∉ P := (Finset.mem_filter.mp hj).2
        simp [hnj]
      rw [hnot, add_zero]
      refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Subtype.eta j j.2⟩)
        (fun j hj ↦ ?_)
      have hjp : j ∈ P := (Finset.mem_filter.mp hj).2
      simp [dite_eq_left hjp]
    rw [hdot]
    exact hvalid _ hext
  obtain ⟨D', hD'c, hD'δ⟩ := exists_derivationDAG_of_isCompact.{u, v, w}
    (fun i (j : P) ↦ hA_nonneg i j.1) (fun i (j : P) ↦ hA_le_one i j.1)
    hcomp' t ht (fun j ↦ hc j.1) hδ hβ_lt hvalid'
  let _ := D'.fintypeV
  let _ := D'.decidableEqV
  let extC : (P → ℤ) → (n → ℤ) := fun d j ↦ if hj : j ∈ P then d ⟨j, hj⟩ else 0
  have hextC_root : extC (D'.c D'.root) = c := by
    ext j
    dsimp only [extC]; split_ifs with hj
    · exact congrFun hD'c ⟨j, hj⟩
    · exact (hc_zero_outside j hj).symm
  refine ⟨
    { V := D'.V
      fintypeV := D'.fintypeV
      decidableEqV := D'.decidableEqV
      wt := D'.wt
      rank := D'.rank
      sink := D'.sink
      root := D'.root
      c := fun v ↦ extC (D'.c v)
      δ := D'.δ
      wt_nonneg := D'.wt_nonneg
      rank_lt_of_wt_pos := D'.rank_lt_of_wt_pos
      rank_le := D'.rank_le
      rank_eq_zero_iff := D'.rank_eq_zero_iff
      rank_root := D'.rank_root
      c_nonneg := fun v j ↦ by
        dsimp only [extC]; split_ifs with hj
        · exact D'.c_nonneg v ⟨j, hj⟩
        · exact le_rfl
      δ_pos := D'.δ_pos
      δ_sink := D'.δ_sink
      c_step := fun {v} hv j ↦ by
        dsimp only [extC]; split_ifs with hj
        · have hstep := D'.c_step hv ⟨j, hj⟩
          refine hstep.trans_eq (Finset.sum_congr rfl fun w _ ↦ ?_)
          by_cases h0 : D'.rank w = 0 <;> simp [h0]
        · simp only [Int.cast_zero]
          refine Finset.sum_nonneg fun w _ ↦ mul_nonneg (D'.wt_nonneg v w) ?_
          split_ifs
          · exact hA_nonneg _ j
          · exact le_rfl
      δ_step := D'.δ_step }, hextC_root, hD'δ⟩

end DerivationDAGExistence

end Papers.arxiv_2607_09222
