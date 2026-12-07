module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25391.BlockEntropic
public import Papers.arxiv_2610_25391.SingleBlockPoincare

/-!
# Block Operator Spectral Gap and Relaxation Time (`lem:block-operator-spectral-gap`)

Proves the orthogonal `L²(μ)` decomposition into `X(U)`-measurable observables and
`E_μ[h | X(U)] = 0` observables, the block-generator Dirichlet energy splitting, the exact
spectral-gap identity `Gap(L_B) = min {|U|, Gap(L^ν)}` (omitting `|U|` when the conditional
mean-zero subspace is trivial), the relaxation-time bound `T_rel(L_B) ≤ C_LD` from entropic
factorization on `ν = μ_U`, and non-degeneracy `exists_pos_spinVar_bufU`
(`lem:block-operator-spectral-gap`, `arXiv:2610.25391v2`, `section/rapid-mixing.tex`,
lines 619--685).

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

- `Papers.arxiv_2610_25391.condExpectU`
- `Papers.arxiv_2610_25391.block_operator_decomp_energies`
- `Papers.arxiv_2610_25391.block_operator_spectral_gap`
- `Papers.arxiv_2610_25391.block_operator_relaxation_time_le`
- `Papers.arxiv_2610_25391.exists_pos_spinVar_bufU`

## Source correspondence

`section/rapid-mixing.tex`, lines 619--685 (`arXiv:2610.25391v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open SimpleGraph ProbabilityTheory
open scoped BigOperators Finset

/-! ### 1. Orthogonal Decomposition and Dirichlet Energy Splitting -/

section OrthogonalDecomposition

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- Conditional expectation `Q f (σ) = E_μ[f | X(U) = σ]` of `f : (V → Fin q) → ℝ` given a
configuration `σ : ↥U → Fin q` on `U`. -/
noncomputable def condExpectU (μ : (V → Fin q) → ℝ) (U : Finset V) (f : (V → Fin q) → ℝ) :
    (↥U → Fin q) → ℝ :=
  fun σ ↦ spinExpect (condSpinDist μ U σ) f

lemma condExpectU_def (μ : (V → Fin q) → ℝ) (U : Finset V) (f : (V → Fin q) → ℝ)
    (σ : ↥U → Fin q) :
    condExpectU μ U f σ = spinExpect (condSpinDist μ U σ) f := by rfl

private lemma spinExpect_condExpectU_sub_eq_zero {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    (U : Finset V) (f : (V → Fin q) → ℝ) :
    ∀ σ : ↥U → Fin q, 0 < pinMass μ U σ →
      spinExpect (condSpinDist μ U σ)
        (fun x ↦ f x - condExpectU μ U f (fun u : ↥U ↦ x u.1)) = 0 := by
  intro σ hσ
  have hprob := isProbDist_condSpinDist hμ hσ
  have hconst :
      spinExpect (condSpinDist μ U σ) (fun x ↦ condExpectU μ U f (fun u : ↥U ↦ x u.1)) =
        condExpectU μ U f σ := by
    rw [spinExpect_def]
    have hsum : ∑ x : V → Fin q,
        condSpinDist μ U σ x * condExpectU μ U f (fun u : ↥U ↦ x u.1) =
        ∑ x : V → Fin q, condSpinDist μ U σ x * condExpectU μ U f σ := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : ∀ u : ↥U, x u.1 = σ u
      · rw [show (fun u : ↥U ↦ x u.1) = σ from funext hx]
      · rw [condSpinDist_def]
        dsimp only
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, zero_mul, zero_mul]
    rw [hsum, ← Finset.sum_mul, hprob.sum_eq_one, one_mul]
  rw [spinExpect_def]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← spinExpect_def, hconst, condExpectU_def, sub_self]

private lemma spinExpect_projU {μ : (V → Fin q) → ℝ} (U : Finset V) (g : (↥U → Fin q) → ℝ) :
    spinExpect μ (fun x ↦ g (fun u : ↥U ↦ x u.1)) = spinExpect (marginalSpinDist μ U) g := by
  rw [spinExpect_def, ← sum_fiberwise_pin (fun x ↦ μ x * g (fun u : ↥U ↦ x u.1)) U,
    spinExpect_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hcongr : ∑ x ∈ Finset.univ.filter (fun x : V → Fin q ↦ ∀ u : ↥U, x u.1 = σ u),
      μ x * g (fun u : ↥U ↦ x u.1) =
      ∑ x ∈ Finset.univ.filter (fun x : V → Fin q ↦ ∀ u : ↥U, x u.1 = σ u), μ x * g σ :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [show (fun u : ↥U ↦ x u.1) = σ from funext (Finset.mem_filter.mp hx).2]
  rw [hcongr, ← Finset.sum_mul, ← pinMass_def, ← marginalSpinDist_def]

private lemma spinExpect_projU_mul_of_condMeanZero {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (U : Finset V) (g : (↥U → Fin q) → ℝ) {h : (V → Fin q) → ℝ}
    (hh : ∀ σ : ↥U → Fin q, 0 < pinMass μ U σ → spinExpect (condSpinDist μ U σ) h = 0) :
    spinExpect μ (fun x ↦ g (fun u : ↥U ↦ x u.1) * h x) = 0 := by
  rw [spinExpect_def, ← sum_fiberwise_pin (fun x ↦ μ x * (g (fun u : ↥U ↦ x u.1) * h x)) U]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  by_cases h0 : pinMass μ U σ = 0
  · exact Finset.sum_eq_zero fun x hx ↦ by
      rw [eq_zero_of_pinMass_eq_zero hμ h0 (Finset.mem_filter.mp hx).2, zero_mul]
  · have hσ : 0 < pinMass μ U σ := lt_of_le_of_ne (pinMass_nonneg hμ U σ) (Ne.symm h0)
    have hcongr : ∑ x ∈ Finset.univ.filter (fun x : V → Fin q ↦ ∀ u : ↥U, x u.1 = σ u),
        μ x * (g (fun u : ↥U ↦ x u.1) * h x) =
        g σ * ∑ x ∈ Finset.univ.filter (fun x : V → Fin q ↦ ∀ u : ↥U, x u.1 = σ u),
          μ x * h x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [show (fun u : ↥U ↦ x u.1) = σ from funext (Finset.mem_filter.mp hx).2]
      ring
    have hexp := spinExpect_condSpinDist_eq_div μ U σ h
    rw [hh σ hσ, eq_comm, div_eq_zero_iff] at hexp
    rcases hexp with hexp0 | hpin0
    · rw [hcongr, hexp0, mul_zero]
    · exact absurd hpin0 h0

private lemma spinVar_projU_add {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) (U : Finset V)
    (g : (↥U → Fin q) → ℝ) {h : (V → Fin q) → ℝ}
    (hh : ∀ σ : ↥U → Fin q, 0 < pinMass μ U σ → spinExpect (condSpinDist μ U σ) h = 0) :
    spinVar μ (fun x ↦ g (fun u : ↥U ↦ x u.1) + h x) =
      spinVar (marginalSpinDist μ U) g + spinExpect μ (fun x ↦ h x ^ 2) := by
  have h1 : spinExpect μ (fun x ↦ (g (fun u : ↥U ↦ x u.1) + h x) ^ 2) =
      spinExpect (marginalSpinDist μ U) (fun σ ↦ g σ ^ 2) +
        spinExpect μ (fun x ↦ h x ^ 2) := by
    have hsq : (fun x : V → Fin q ↦ (g (fun u : ↥U ↦ x u.1) + h x) ^ 2) =
        fun x ↦ g (fun u : ↥U ↦ x u.1) ^ 2 + 2 * (g (fun u : ↥U ↦ x u.1) * h x) + h x ^ 2 :=
      funext fun _ ↦ by ring
    rw [hsq, spinExpect_add, spinExpect_add, spinExpect_smul,
      spinExpect_projU U (fun σ ↦ g σ ^ 2),
      spinExpect_projU_mul_of_condMeanZero hμ.nonneg U g hh, mul_zero, add_zero]
  have h2 : spinExpect μ (fun x ↦ g (fun u : ↥U ↦ x u.1) + h x) =
      spinExpect (marginalSpinDist μ U) g := by
    rw [spinExpect_add, spinExpect_projU U g]
    have hh0 := spinExpect_projU_mul_of_condMeanZero hμ.nonneg U (fun _ ↦ 1) hh
    simp only [one_mul] at hh0
    rw [hh0, add_zero]
  rw [spinVar_def, spinVar_def, h1, h2]
  ring

private lemma spinExpect_condSpinDist_insert_compl_projU_mul {μ : (V → Fin q) → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (U : Finset V) (u : V) (φ : (↥U → Fin q) → ℝ) {h : (V → Fin q) → ℝ}
    (hh : ∀ σ : ↥U → Fin q, 0 < pinMass μ U σ → spinExpect (condSpinDist μ U σ) h = 0)
    (τ : (((insert u Uᶜ)ᶜ : Finset V) : Finset V) → Fin q) :
    spinExpect (condSpinDist μ (insert u Uᶜ)ᶜ τ)
      (fun x ↦ φ (fun w : ↥U ↦ x w.1) * h x) = 0 := by
  let Λ := (insert u Uᶜ)ᶜ
  have hvU (v : ↥Λ) : v.1 ∈ U :=
    Finset.notMem_compl.mp fun hm ↦ Finset.mem_compl.mp v.2 (Finset.mem_insert_of_mem hm)
  rw [spinExpect_condSpinDist_eq_div]
  have hnum :
      (∑ x ∈ Finset.univ.filter (fun x : V → Fin q ↦ ∀ v : ↥Λ, x v.1 = τ v),
          μ x * (φ (fun w : ↥U ↦ x w.1) * h x)) = 0 := by
    rw [Finset.sum_filter, ← sum_fiberwise_pin (fun x ↦
      if ∀ v : ↥Λ, x v.1 = τ v then μ x * (φ (fun w : ↥U ↦ x w.1) * h x) else 0) U]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    by_cases hσ_pin : ∀ v : ↥Λ, σ ⟨v.1, hvU v⟩ = τ v
    · have hcongr :
          ∑ x ∈ Finset.univ.filter (fun x : V → Fin q ↦ ∀ w : ↥U, x w.1 = σ w),
            (if ∀ v : ↥Λ, x v.1 = τ v then μ x * (φ (fun w : ↥U ↦ x w.1) * h x) else 0) =
            φ σ * ∑ x ∈ Finset.univ.filter (fun x : V → Fin q ↦ ∀ w : ↥U, x w.1 = σ w),
              μ x * h x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hfx := (Finset.mem_filter.mp hx).2
        have hxτ : ∀ v : ↥Λ, x v.1 = τ v := fun v ↦ (hfx ⟨v.1, hvU v⟩).trans (hσ_pin v)
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hxτ hn,
          show (fun w : ↥U ↦ x w.1) = σ from funext hfx]
        ring
      rw [hcongr]
      by_cases h0 : pinMass μ U σ = 0
      · rw [Finset.sum_eq_zero fun x hx ↦ by
          rw [eq_zero_of_pinMass_eq_zero hμ h0 (Finset.mem_filter.mp hx).2, zero_mul], mul_zero]
      · have hσ : 0 < pinMass μ U σ := lt_of_le_of_ne (pinMass_nonneg hμ U σ) (Ne.symm h0)
        have hexp := spinExpect_condSpinDist_eq_div μ U σ h
        rw [hh σ hσ, eq_comm, div_eq_zero_iff] at hexp
        rcases hexp with hexp0 | hpin0
        · rw [hexp0, mul_zero]
        · exact absurd hpin0 h0
    · refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx_not : ¬ ∀ v : ↥Λ, x v.1 = τ v := fun hxτ ↦ hσ_pin fun v ↦
        ((Finset.mem_filter.mp hx).2 ⟨v.1, hvU v⟩).symm.trans (hxτ v)
      exact ite_eq_right_iff.mpr fun hn ↦ absurd hn hx_not
  rw [hnum, zero_div]

private lemma sum_marginalSpinDist_filter_eq''
    (μ : (V → Fin q) → ℝ) (W : Finset V) (P : (↥W → Fin q) → Prop) [DecidablePred P] :
    ∑ σ ∈ Finset.univ.filter P, marginalSpinDist μ W σ =
      ∑ x ∈ Finset.univ.filter (fun x : V → Fin q ↦ P (fun w : ↥W ↦ x w.1)), μ x := by
  have hν_eq : ∀ σ : ↥W → Fin q, marginalSpinDist μ W σ =
      ∑ x ∈ Finset.univ.filter (fun x : V → Fin q ↦ ∀ w : ↥W, x w.1 = σ w), μ x := by
    intro σ; rw [marginalSpinDist_def, pinMass_def]
  simp_rw [hν_eq]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter fun x : V → Fin q ↦ P (fun w : ↥W ↦ x w.1))
    (t := Finset.univ.filter P) (g := fun x (w : ↥W) ↦ x w.1)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩) μ
  refine Eq.trans (Finset.sum_congr rfl fun σ hσ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl) hfib
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
  exact ⟨fun h ↦ ⟨funext h ▸ (Finset.mem_filter.mp hσ).2, h⟩, (·.2)⟩

private lemma condSpinVar_insert_compl_projU_add {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    (U : Finset V) {u : V} (hu : u ∈ U) (g : (↥U → Fin q) → ℝ) {h : (V → Fin q) → ℝ}
    (hh : ∀ σ : ↥U → Fin q, 0 < pinMass μ U σ → spinExpect (condSpinDist μ U σ) h = 0) :
    condSpinVar μ (insert u Uᶜ) (fun x ↦ g (fun w : ↥U ↦ x w.1) + h x) =
      condSpinVar (marginalSpinDist μ U) {⟨u, hu⟩} g + spinExpect μ (fun x ↦ h x ^ 2) := by
  let Λ := (insert u Uᶜ)ᶜ
  let ν := marginalSpinDist μ U
  have hvU (v : ↥Λ) : v.1 ∈ U :=
    Finset.notMem_compl.mp fun hm ↦ Finset.mem_compl.mp v.2 (Finset.mem_insert_of_mem hm)
  have hv_ne (v : ↥Λ) : v.1 ≠ u := fun heq ↦
    Finset.mem_compl.mp v.2 (heq ▸ Finset.mem_insert_self u Uᶜ)
  let eΛ : ↥Λ ≃ ↥(({⟨u, hu⟩} : Finset ↥U)ᶜ) :=
    { toFun := fun v ↦ ⟨⟨v.1, hvU v⟩, Finset.mem_compl.mpr
        (Finset.notMem_singleton.mpr (fun heq ↦ hv_ne v (congrArg Subtype.val heq)))⟩
      invFun := fun w ↦ ⟨w.1.1, Finset.mem_compl.mpr fun hm ↦ by
        rcases Finset.mem_insert.mp hm with hwu | hwU
        · exact Finset.notMem_singleton.mp (Finset.mem_compl.mp w.2) (Subtype.ext hwu)
        · exact Finset.mem_compl.mp hwU w.1.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  let eT : (↥Λ → Fin q) ≃ (↥(({⟨u, hu⟩} : Finset ↥U)ᶜ) → Fin q) :=
    { toFun := fun τ ↦ τ ∘ eΛ.symm
      invFun := fun τ' ↦ τ' ∘ eΛ
      left_inv := fun τ ↦ funext fun v ↦ by simp
      right_inv := fun τ' ↦ funext fun w ↦ by simp }
  have hfib_split (τ : ↥Λ → Fin q) :
      spinVar (condSpinDist μ Λ τ) (fun x ↦ g (fun w : ↥U ↦ x w.1) + h x) =
        spinVar (condSpinDist μ Λ τ) (fun x ↦ g (fun w : ↥U ↦ x w.1)) +
          spinExpect (condSpinDist μ Λ τ) (fun x ↦ h x ^ 2) := by
    have hmul0 := spinExpect_condSpinDist_insert_compl_projU_mul hμ.nonneg U u g hh τ
    have hh0 := spinExpect_condSpinDist_insert_compl_projU_mul hμ.nonneg U u (fun _ ↦ 1) hh τ
    simp only [one_mul] at hh0
    have h1 : spinExpect (condSpinDist μ Λ τ)
        (fun x ↦ (g (fun w : ↥U ↦ x w.1) + h x) ^ 2) =
        spinExpect (condSpinDist μ Λ τ) (fun x ↦ g (fun w : ↥U ↦ x w.1) ^ 2) +
          spinExpect (condSpinDist μ Λ τ) (fun x ↦ h x ^ 2) := by
      have hsq : (fun x : V → Fin q ↦ (g (fun w : ↥U ↦ x w.1) + h x) ^ 2) =
          fun x ↦ g (fun w : ↥U ↦ x w.1) ^ 2 + 2 * (g (fun w : ↥U ↦ x w.1) * h x) + h x ^ 2 :=
        funext fun _ ↦ by ring
      rw [hsq, spinExpect_add, spinExpect_add, spinExpect_smul, hmul0, mul_zero, add_zero]
    have h2 : spinExpect (condSpinDist μ Λ τ) (fun x ↦ g (fun w : ↥U ↦ x w.1) + h x) =
        spinExpect (condSpinDist μ Λ τ) (fun x ↦ g (fun w : ↥U ↦ x w.1)) := by
      rw [spinExpect_add, hh0, add_zero]
    rw [spinVar_def, spinVar_def, h1, h2]
    ring
  have hagree_iff (τ : ↥Λ → Fin q) (σ : ↥U → Fin q) :
      (∀ w : ↥(({⟨u, hu⟩} : Finset ↥U)ᶜ), σ w.1 = eT τ w) ↔ (∀ v : ↥Λ, σ ⟨v.1, hvU v⟩ = τ v) :=
    ⟨fun h w ↦ by simpa [eT, eΛ] using h (eΛ w), fun h w ↦ by
      have := h (eΛ.symm w)
      exact this⟩
  have hpin_eq (τ : ↥Λ → Fin q) : pinMass ν {⟨u, hu⟩}ᶜ (eT τ) = pinMass μ Λ τ := by
    rw [pinMass_def, sum_marginalSpinDist_filter_eq'', pinMass_def]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hagree_iff τ (fun w : ↥U ↦ x w.1)
  have hexp_eq (τ : ↥Λ → Fin q) (φ : (↥U → Fin q) → ℝ) :
      spinExpect (condSpinDist ν {⟨u, hu⟩}ᶜ (eT τ)) φ =
        spinExpect (condSpinDist μ Λ τ) (fun x ↦ φ (fun w : ↥U ↦ x w.1)) := by
    rw [spinExpect_condSpinDist_eq_div, spinExpect_condSpinDist_eq_div, hpin_eq τ]
    congr 1
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun x : V → Fin q ↦ ∀ v : ↥Λ, x v.1 = τ v))
      (t := Finset.univ.filter (fun σ : ↥U → Fin q ↦
        ∀ w : ↥(({⟨u, hu⟩} : Finset ↥U)ᶜ), σ w.1 = eT τ w))
      (g := fun x (w : ↥U) ↦ x w.1)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hagree_iff τ (fun w : ↥U ↦ x w.1)).mpr (Finset.mem_filter.mp hx).2⟩)
      (fun x ↦ μ x * φ (fun w : ↥U ↦ x w.1))
    rw [← hfib]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    dsimp only [ν]
    rw [marginalSpinDist_def, pinMass_def, Finset.sum_mul]
    refine Finset.sum_congr ?_ fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h1 ↦ ⟨fun v ↦ (h1 ⟨v.1, hvU v⟩).trans
        ((hagree_iff τ σ).mp (Finset.mem_filter.mp hσ).2 v), funext h1⟩,
      fun ⟨_, h2⟩ v ↦ congrFun h2 v⟩
  have hvar_eq (τ : ↥Λ → Fin q) :
      spinVar (condSpinDist μ Λ τ) (fun x ↦ g (fun w : ↥U ↦ x w.1)) =
        spinVar (condSpinDist ν {⟨u, hu⟩}ᶜ (eT τ)) g := by
    simp only [spinVar_def, hexp_eq τ]
  have hsum_h :
      (∑ τ : ↥Λ → Fin q, marginalSpinDist μ Λ τ *
          spinExpect (condSpinDist μ Λ τ) (fun x ↦ h x ^ 2)) =
        spinExpect μ (fun x ↦ h x ^ 2) := by
    rw [spinExpect_def, ← sum_fiberwise_pin (fun x ↦ μ x * h x ^ 2) Λ]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases h0 : pinMass μ Λ τ = 0
    · rw [marginalSpinDist_def, h0, zero_mul]
      exact (Finset.sum_eq_zero fun x hx ↦ by
        rw [eq_zero_of_pinMass_eq_zero hμ.nonneg h0 (Finset.mem_filter.mp hx).2, zero_mul]).symm
    · rw [marginalSpinDist_def, spinExpect_condSpinDist_eq_div, mul_div_cancel₀ _ h0]
  have hsum_g :
      (∑ τ : ↥Λ → Fin q, marginalSpinDist μ Λ τ *
          spinVar (condSpinDist μ Λ τ) (fun x ↦ g (fun w : ↥U ↦ x w.1))) =
        condSpinVar ν {⟨u, hu⟩} g := by
    rw [condSpinVar_def, ← Equiv.sum_comp eT]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [marginalSpinDist_def, marginalSpinDist_def, hpin_eq τ, hvar_eq τ]
  rw [condSpinVar_def]
  change ∑ τ : ↥Λ → Fin q, marginalSpinDist μ Λ τ *
      spinVar (condSpinDist μ Λ τ) (fun x ↦ g (fun w : ↥U ↦ x w.1) + h x) = _
  simp_rw [hfib_split, mul_add, Finset.sum_add_distrib]
  rw [hsum_g, hsum_h]

private lemma spinDirichletEnergy_blockDynamicsGen_projU_add {μ : (V → Fin q) → ℝ}
    (hμ : IsProbDist μ) (U : Finset V) (g : (↥U → Fin q) → ℝ) {h : (V → Fin q) → ℝ}
    (hh : ∀ σ : ↥U → Fin q, 0 < pinMass μ U σ → spinExpect (condSpinDist μ U σ) h = 0) :
    let B := U.image (fun u ↦ insert u Uᶜ)
    let L_B := blockDynamicsGen μ B (fun _ ↦ 1)
    let ν := marginalSpinDist μ U
    spinDirichletEnergy μ L_B (fun x ↦ g (fun u : ↥U ↦ x u.1) + h x) =
      spinDirichletEnergy ν (singleSiteContinuousGen ν) g +
        (U.card : ℝ) * spinExpect μ (fun x ↦ h x ^ 2) := by
  intro B L_B ν
  have hinj : Set.InjOn (fun u ↦ insert u Uᶜ) (U : Set V) := by
    intro u₁ hu₁ u₂ hu₂ heq
    dsimp only at heq
    have hu₁_mem : u₁ ∈ insert u₂ Uᶜ := by rw [← heq]; exact Finset.mem_insert_self u₁ Uᶜ
    rcases Finset.mem_insert.mp hu₁_mem with rfl | hcompl
    · rfl
    · exact absurd (Finset.mem_coe.mp hu₁) (Finset.mem_compl.mp hcompl)
  rw [spinDirichletEnergy_blockDynamicsGen hμ.nonneg B (fun _ ↦ 1),
    Finset.sum_image hinj, ← Finset.sum_attach U, Finset.attach_eq_univ]
  simp_rw [one_mul]
  have hsum :
      ∑ u : ↥U, condSpinVar μ (insert u.1 Uᶜ) (fun x ↦ g (fun w : ↥U ↦ x w.1) + h x) =
        ∑ u : ↥U, (condSpinVar ν {u} g + spinExpect μ (fun x ↦ h x ^ 2)) :=
    Finset.sum_congr rfl fun u _ ↦ condSpinVar_insert_compl_projU_add hμ U u.2 g hh
  rw [hsum, Finset.sum_add_distrib, ← spinDirichletEnergy_singleSiteContinuousGen
    (isProbDist_marginalSpinDist hμ U).nonneg g, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul]

/-- **Orthogonal variance and Dirichlet energy splitting (`lem:block-operator-spectral-gap`)**:
every observable `f : (V → Fin q) → ℝ` decomposes as `f(x) = g(x(U)) + h(x)` with
`g = condExpectU μ U f` and `E_μ[h | X(U)] = 0`, satisfying
`spinVar μ f = spinVar ν g + E_μ[h^2]` and
`E_{L_B}(f) = E_{L^ν}(g) + |U| * E_μ[h^2]`. -/
theorem block_operator_decomp_energies {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) (U : Finset V)
    (f : (V → Fin q) → ℝ) :
    let B := U.image (fun u ↦ insert u Uᶜ)
    let L_B := blockDynamicsGen μ B (fun _ ↦ 1)
    let ν := marginalSpinDist μ U
    let g := condExpectU μ U f
    let h := fun x : V → Fin q ↦ f x - g (fun u : ↥U ↦ x u.1)
    (∀ σ : ↥U → Fin q, 0 < pinMass μ U σ → spinExpect (condSpinDist μ U σ) h = 0) ∧
      spinVar μ f = spinVar ν g + spinExpect μ (fun x ↦ h x ^ 2) ∧
      spinDirichletEnergy μ L_B f =
        spinDirichletEnergy ν (singleSiteContinuousGen ν) g +
          (U.card : ℝ) * spinExpect μ (fun x ↦ h x ^ 2) := by
  intro B L_B ν g h
  have hh := spinExpect_condExpectU_sub_eq_zero hμ U f
  have hf_eq : f = fun x ↦ g (fun u : ↥U ↦ x u.1) + h x := funext fun x ↦ by dsimp [h]; ring
  refine ⟨hh, ?_, ?_⟩
  · conv_lhs => rw [hf_eq]
    exact spinVar_projU_add hμ U g hh
  · conv_lhs => rw [hf_eq]
    exact spinDirichletEnergy_blockDynamicsGen_projU_add hμ U g hh

end OrthogonalDecomposition

/-! ### 2. Block Spectral Gap, Relaxation Time, and Non-Degeneracy -/

section SpectralGapAndRelaxation

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

private lemma markovVar_eq_spinVar {W : Type*} [Fintype W] [DecidableEq W] (μ f : (W → Fin q) → ℝ) :
    markovVar μ f = spinVar μ f := by rfl

private lemma spinSpectralGap_eq_sInf' {S : Type*} [Fintype S] (μ : S → ℝ) (L : Matrix S S ℝ) :
    spinSpectralGap μ L = sInf {r : ℝ | ∃ f : S → ℝ,
      0 < markovVar μ f ∧ r = spinDirichletEnergy μ L f / markovVar μ f} := rfl

private lemma dirichlet_singleSite_eq_zero_of_spinVar_eq_zero {ν : (V → Fin q) → ℝ}
    (hν : IsProbDist ν) {g : (V → Fin q) → ℝ} (hg : spinVar ν g = 0) :
    spinDirichletEnergy ν (singleSiteContinuousGen ν) g = 0 := by
  rw [spinDirichletEnergy_singleSiteContinuousGen hν.nonneg]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  have htot := spinVar_eq_condSpinVar_add hν {v} g
  rw [hg] at htot
  have h1 := condSpinVar_nonneg hν {v} g
  have h2 := spinVar_nonneg hν (blockHeatBath ν {v} g)
  linarith

/-- **Block operator spectral gap (`lem:block-operator-spectral-gap`)**: for
`B = {insert u Uᶜ | u ∈ U}` with unit weights, `L_B = blockDynamicsGen μ B (fun _ ↦ 1)`, and
`ν = marginalSpinDist μ U`:
1. When both `Var_ν` and the conditional-mean-zero subspace `H = {h | E_μ[h | X(U)] = 0}` are
   nontrivial, `spinSpectralGap μ L_B = min |U| (spinSpectralGap ν (singleSiteContinuousGen ν))`.
2. When `H` is trivial on `supp(μ)`,
   `spinSpectralGap μ L_B = spinSpectralGap ν (singleSiteContinuousGen ν)`.
3. When `ν` is deterministic (`∀ g, ¬ 0 < spinVar ν g`) and `H` is nontrivial,
   `spinSpectralGap μ L_B = |U|`. -/
theorem block_operator_spectral_gap {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) (U : Finset V) :
    let B := U.image (fun u ↦ insert u Uᶜ)
    let L_B := blockDynamicsGen μ B (fun _ ↦ 1)
    let ν := marginalSpinDist μ U
    let HasPosG := ∃ g : (↥U → Fin q) → ℝ, 0 < spinVar ν g
    let HasPosH := ∃ h : (V → Fin q) → ℝ,
      (∀ σ : ↥U → Fin q, 0 < pinMass μ U σ → spinExpect (condSpinDist μ U σ) h = 0) ∧
        0 < spinExpect μ (fun x ↦ h x ^ 2)
    (HasPosG → HasPosH →
      spinSpectralGap μ L_B = min (U.card : ℝ) (spinSpectralGap ν (singleSiteContinuousGen ν))) ∧
    (¬ HasPosH →
      spinSpectralGap μ L_B = spinSpectralGap ν (singleSiteContinuousGen ν)) ∧
    (¬ HasPosG → HasPosH → spinSpectralGap μ L_B = (U.card : ℝ)) := by
  intro B L_B ν HasPosG HasPosH
  have hν_prob : IsProbDist ν := isProbDist_marginalSpinDist hμ U
  have hE_LB_nn (f : (V → Fin q) → ℝ) : 0 ≤ spinDirichletEnergy μ L_B f := by
    rw [spinDirichletEnergy_blockDynamicsGen hμ.nonneg]
    exact Finset.sum_nonneg fun b _ ↦ by rw [one_mul]; exact condSpinVar_nonneg hμ b f
  have hE_ν_nn (g : (↥U → Fin q) → ℝ) :
      0 ≤ spinDirichletEnergy ν (singleSiteContinuousGen ν) g := by
    rw [spinDirichletEnergy_singleSiteContinuousGen hν_prob.nonneg]
    exact Finset.sum_nonneg fun u _ ↦ condSpinVar_nonneg hν_prob {u} g
  have hSB_bdd : BddBelow {r : ℝ | ∃ f : (V → Fin q) → ℝ,
      0 < markovVar μ f ∧ r = spinDirichletEnergy μ L_B f / markovVar μ f} :=
    ⟨0, by rintro _ ⟨f, hf, rfl⟩; exact div_nonneg (hE_LB_nn f) hf.le⟩
  have hSν_bdd : BddBelow {r : ℝ | ∃ g : (↥U → Fin q) → ℝ,
      0 < markovVar ν g ∧
        r = spinDirichletEnergy ν (singleSiteContinuousGen ν) g / markovVar ν g} :=
    ⟨0, by rintro _ ⟨g, hg, rfl⟩; exact div_nonneg (hE_ν_nn g) hg.le⟩
  have hlhs_lift (g : (↥U → Fin q) → ℝ) :
      spinVar μ (fun x ↦ g (fun u : ↥U ↦ x u.1)) = spinVar ν g ∧
        spinDirichletEnergy μ L_B (fun x ↦ g (fun u : ↥U ↦ x u.1)) =
          spinDirichletEnergy ν (singleSiteContinuousGen ν) g := by
    have hh0 : ∀ σ : ↥U → Fin q, 0 < pinMass μ U σ →
        spinExpect (condSpinDist μ U σ) (fun _ ↦ (0 : ℝ)) = 0 := fun _ _ ↦ by
      simp [spinExpect_def]
    have hv := spinVar_projU_add hμ U g hh0
    have he := spinDirichletEnergy_blockDynamicsGen_projU_add hμ U g hh0
    simpa [spinExpect_def] using And.intro hv he
  refine ⟨fun hG hH ↦ ?_, fun hnoH ↦ ?_, fun hnoG hH ↦ ?_⟩
  · obtain ⟨g₀, hg₀⟩ := hG
    obtain ⟨h₀, hh₀_mean, hh₀_pos⟩ := hH
    have hU_mem : (U.card : ℝ) ∈ {r : ℝ | ∃ f : (V → Fin q) → ℝ,
        0 < markovVar μ f ∧ r = spinDirichletEnergy μ L_B f / markovVar μ f} := by
      have hv : markovVar μ h₀ = spinExpect μ (fun x ↦ h₀ x ^ 2) := by
        rw [markovVar_eq_spinVar]
        have hv' := spinVar_projU_add hμ U 0 hh₀_mean
        change spinVar μ (fun x ↦ 0 + h₀ x) = _ at hv'
        simpa [spinVar_def, spinExpect_def] using hv'
      have he :
          spinDirichletEnergy μ L_B h₀ = (U.card : ℝ) * spinExpect μ (fun x ↦ h₀ x ^ 2) := by
        have he' := spinDirichletEnergy_blockDynamicsGen_projU_add hμ U 0 hh₀_mean
        change spinDirichletEnergy μ L_B (fun x ↦ 0 + h₀ x) =
          spinDirichletEnergy ν (singleSiteContinuousGen ν) 0 +
            (U.card : ℝ) * spinExpect μ (fun x ↦ h₀ x ^ 2) at he'
        have hE0 : spinDirichletEnergy ν (singleSiteContinuousGen ν) 0 = 0 :=
          dirichlet_singleSite_eq_zero_of_spinVar_eq_zero hν_prob
            (by simp [spinVar_def, spinExpect_def])
        simpa [hE0] using he'
      refine ⟨h₀, hv.symm ▸ hh₀_pos, ?_⟩
      rw [he, hv, mul_div_cancel_right₀ _ hh₀_pos.ne']
    have hsub_set : ∀ r ∈ {r : ℝ | ∃ g : (↥U → Fin q) → ℝ, 0 < markovVar ν g ∧
          r = spinDirichletEnergy ν (singleSiteContinuousGen ν) g / markovVar ν g},
        r ∈ {r : ℝ | ∃ f : (V → Fin q) → ℝ, 0 < markovVar μ f ∧
          r = spinDirichletEnergy μ L_B f / markovVar μ f} := by
      rintro r ⟨g, hg, rfl⟩
      obtain ⟨hv, he⟩ := hlhs_lift g
      rw [markovVar_eq_spinVar] at hg
      refine ⟨fun x ↦ g (fun u : ↥U ↦ x u.1), ?_, ?_⟩
      · rw [markovVar_eq_spinVar, hv]; exact hg
      · rw [markovVar_eq_spinVar, markovVar_eq_spinVar, hv, he]
    have hle_U : spinSpectralGap μ L_B ≤ (U.card : ℝ) := csInf_le hSB_bdd hU_mem
    have hle_gap : spinSpectralGap μ L_B ≤ spinSpectralGap ν (singleSiteContinuousGen ν) := by
      refine le_csInf ⟨_, g₀, hg₀, rfl⟩ fun r hr ↦ ?_
      exact csInf_le hSB_bdd (hsub_set r hr)
    have hge_min : min (U.card : ℝ) (spinSpectralGap ν (singleSiteContinuousGen ν)) ≤
        spinSpectralGap μ L_B := by
      refine le_csInf ⟨_, hU_mem⟩ ?_
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨hh_mean, hf_var, hf_en⟩ := block_operator_decomp_energies hμ U f
      set g := condExpectU μ U f
      set h := fun x : V → Fin q ↦ f x - g (fun u : ↥U ↦ x u.1)
      have hvar_g : 0 ≤ spinVar ν g := spinVar_nonneg hν_prob g
      have hEh2 : 0 ≤ spinExpect μ (fun x ↦ h x ^ 2) :=
        spinExpect_nonneg hμ.nonneg fun _ ↦ sq_nonneg _
      have hgap_g : spinSpectralGap ν (singleSiteContinuousGen ν) * spinVar ν g ≤
          spinDirichletEnergy ν (singleSiteContinuousGen ν) g := by
        rcases eq_or_lt_of_le hvar_g with hg0 | hg_pos
        · rw [← hg0, mul_zero, dirichlet_singleSite_eq_zero_of_spinVar_eq_zero hν_prob hg0.symm]
        · exact (le_div_iff₀ hg_pos).mp (csInf_le hSν_bdd ⟨g, hg_pos, rfl⟩)
      have hm_le : min (U.card : ℝ) (spinSpectralGap ν (singleSiteContinuousGen ν)) *
          markovVar μ f ≤ spinDirichletEnergy μ L_B f := by
        rw [markovVar_eq_spinVar, hf_var, hf_en, mul_add]
        refine add_le_add ?_ ?_
        · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hvar_g).trans hgap_g
        · exact mul_le_mul_of_nonneg_right (min_le_left _ _) hEh2
      exact (le_div_iff₀ hf).mpr hm_le
    exact le_antisymm (le_min hle_U hle_gap) hge_min
  · have hset_eq : {r : ℝ | ∃ f : (V → Fin q) → ℝ, 0 < markovVar μ f ∧
          r = spinDirichletEnergy μ L_B f / markovVar μ f} =
        {r : ℝ | ∃ g : (↥U → Fin q) → ℝ, 0 < markovVar ν g ∧
          r = spinDirichletEnergy ν (singleSiteContinuousGen ν) g / markovVar ν g} := by
      ext r
      constructor
      · rintro ⟨f, hf, rfl⟩
        obtain ⟨hh_mean, hf_var, hf_en⟩ := block_operator_decomp_energies hμ U f
        set g := condExpectU μ U f
        set h := fun x : V → Fin q ↦ f x - g (fun u : ↥U ↦ x u.1)
        have hh2_nn : 0 ≤ spinExpect μ (fun x ↦ h x ^ 2) :=
          spinExpect_nonneg hμ.nonneg fun _ ↦ sq_nonneg _
        have hh2_zero : spinExpect μ (fun x ↦ h x ^ 2) = 0 := by
          by_contra hne
          exact hnoH ⟨h, hh_mean, lt_of_le_of_ne hh2_nn (Ne.symm hne)⟩
        rw [markovVar_eq_spinVar] at hf ⊢
        rw [hf_var, hh2_zero, add_zero] at hf ⊢
        rw [hf_en, hh2_zero, mul_zero, add_zero]
        exact ⟨g, hf, by rw [markovVar_eq_spinVar]⟩
      · rintro ⟨g, hg, rfl⟩
        obtain ⟨hv, he⟩ := hlhs_lift g
        rw [markovVar_eq_spinVar] at hg ⊢
        refine ⟨fun x ↦ g (fun u : ↥U ↦ x u.1), ?_, ?_⟩
        · rw [markovVar_eq_spinVar, hv]; exact hg
        · rw [markovVar_eq_spinVar, hv, he]
    rw [spinSpectralGap_eq_sInf', spinSpectralGap_eq_sInf', hset_eq]
  · obtain ⟨h₀, hh₀_mean, hh₀_pos⟩ := hH
    have hset_eq : {r : ℝ | ∃ f : (V → Fin q) → ℝ, 0 < markovVar μ f ∧
          r = spinDirichletEnergy μ L_B f / markovVar μ f} = {(U.card : ℝ)} := by
      ext r
      constructor
      · rintro ⟨f, hf, rfl⟩
        obtain ⟨hh_mean, hf_var, hf_en⟩ := block_operator_decomp_energies hμ U f
        set g := condExpectU μ U f
        set h := fun x : V → Fin q ↦ f x - g (fun u : ↥U ↦ x u.1)
        have hvar_g0 : spinVar ν g = 0 :=
          le_antisymm (not_lt.mp fun hlt ↦ hnoG ⟨g, hlt⟩) (spinVar_nonneg hν_prob g)
        have hen_g0 : spinDirichletEnergy ν (singleSiteContinuousGen ν) g = 0 :=
          dirichlet_singleSite_eq_zero_of_spinVar_eq_zero hν_prob hvar_g0
        rw [markovVar_eq_spinVar] at hf ⊢
        rw [hf_var, hvar_g0, zero_add] at hf ⊢
        rw [hf_en, hen_g0, zero_add, mul_div_cancel_right₀ _ hf.ne']
        exact Set.mem_singleton _
      · rintro rfl
        have hv : markovVar μ h₀ = spinExpect μ (fun x ↦ h₀ x ^ 2) := by
          rw [markovVar_eq_spinVar]
          have hv' := spinVar_projU_add hμ U 0 hh₀_mean
          change spinVar μ (fun x ↦ 0 + h₀ x) = _ at hv'
          simpa [spinVar_def, spinExpect_def] using hv'
        have he :
            spinDirichletEnergy μ L_B h₀ = (U.card : ℝ) * spinExpect μ (fun x ↦ h₀ x ^ 2) := by
          have he' := spinDirichletEnergy_blockDynamicsGen_projU_add hμ U 0 hh₀_mean
          change spinDirichletEnergy μ L_B (fun x ↦ 0 + h₀ x) =
            spinDirichletEnergy ν (singleSiteContinuousGen ν) 0 +
              (U.card : ℝ) * spinExpect μ (fun x ↦ h₀ x ^ 2) at he'
          have hE0 : spinDirichletEnergy ν (singleSiteContinuousGen ν) 0 = 0 :=
            dirichlet_singleSite_eq_zero_of_spinVar_eq_zero hν_prob
              (by simp [spinVar_def, spinExpect_def])
          simpa [hE0] using he'
        refine ⟨h₀, hv.symm ▸ hh₀_pos, ?_⟩
        rw [he, hv, mul_div_cancel_right₀ _ hh₀_pos.ne']
    rw [spinSpectralGap_eq_sInf', hset_eq, csInf_singleton]

/-- **Block relaxation time from marginal entropic factorization**
(`lem:block-operator-spectral-gap`): if `U.Nonempty`, `ν = marginalSpinDist μ U` has a
non-constant observable and satisfies single-site entropic factorization with constant `C_LD ≥ 0`,
then `|U|⁻¹ ≤ C_LD` (so `0 < C_LD`), `L_B` satisfies the Poincaré inequality with constant `C_LD`,
`discRelaxationTime μ L_B ≤ C_LD`, and `0 < spinSpectralGap μ L_B`. -/
theorem block_operator_relaxation_time_le {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    {U : Finset V} (hU : U.Nonempty) {C_LD : ℝ} (hCLD : 0 ≤ C_LD)
    (hne_ν : ∃ g : (↥U → Fin q) → ℝ, 0 < spinVar (marginalSpinDist μ U) g)
    (hent : ∀ f : (↥U → Fin q) → ℝ, (∀ x, 0 ≤ f x) →
      spinEnt (marginalSpinDist μ U) f ≤
        C_LD * ∑ u : ↥U, condSpinEnt (marginalSpinDist μ U) {u} f) :
    let B := U.image (fun u ↦ insert u Uᶜ)
    let L_B := blockDynamicsGen μ B (fun _ ↦ 1)
    (U.card : ℝ)⁻¹ ≤ C_LD ∧
      (∀ f : (V → Fin q) → ℝ, spinVar μ f ≤ C_LD * spinDirichletEnergy μ L_B f) ∧
      discRelaxationTime μ L_B ≤ C_LD ∧
      0 < spinSpectralGap μ L_B := by
  intro B L_B
  let ν := marginalSpinDist μ U
  have hν_prob : IsProbDist ν := isProbDist_marginalSpinDist hμ U
  obtain ⟨g₀, hg₀⟩ := hne_ν
  have hpoin_g₀ := (poincare_of_entropic_factorization hν_prob hCLD hent g₀).1
  have hcond_le (u : ↥U) : condSpinVar ν {u} g₀ ≤ spinVar ν g₀ := by
    have htot := spinVar_eq_condSpinVar_add hν_prob {u} g₀
    linarith [spinVar_nonneg hν_prob (blockHeatBath ν {u} g₀)]
  have hsum_le : ∑ u : ↥U, condSpinVar ν {u} g₀ ≤ (U.card : ℝ) * spinVar ν g₀ := by
    calc ∑ u : ↥U, condSpinVar ν {u} g₀
        ≤ ∑ _u : ↥U, spinVar ν g₀ := Finset.sum_le_sum fun u _ ↦ hcond_le u
      _ = (U.card : ℝ) * spinVar ν g₀ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hmul_le : spinVar ν g₀ ≤ C_LD * (U.card : ℝ) * spinVar ν g₀ := by
    calc spinVar ν g₀ ≤ C_LD * ∑ u : ↥U, condSpinVar ν {u} g₀ := hpoin_g₀
      _ ≤ C_LD * ((U.card : ℝ) * spinVar ν g₀) := mul_le_mul_of_nonneg_left hsum_le hCLD
      _ = C_LD * (U.card : ℝ) * spinVar ν g₀ := by ring
  have h1_le : 1 ≤ C_LD * (U.card : ℝ) := by
    by_contra hlt; push Not at hlt
    have : C_LD * (U.card : ℝ) * spinVar ν g₀ < 1 * spinVar ν g₀ :=
      mul_lt_mul_of_pos_right hlt hg₀
    linarith
  have hU_pos : (0 : ℝ) < U.card := Nat.cast_pos.mpr hU.card_pos
  have hCLD_pos : 0 < C_LD := by
    by_contra h0
    have hc0 : C_LD = 0 := le_antisymm (not_lt.mp h0) hCLD
    rw [hc0, zero_mul] at h1_le; linarith
  have hUinv_le : (U.card : ℝ)⁻¹ ≤ C_LD := by
    rw [inv_eq_one_div, div_le_iff₀ hU_pos]
    linarith
  have hpoin_μ : ∀ f : (V → Fin q) → ℝ, spinVar μ f ≤ C_LD * spinDirichletEnergy μ L_B f := by
    intro f
    obtain ⟨hh_mean, hf_var, hf_en⟩ := block_operator_decomp_energies hμ U f
    set g := condExpectU μ U f
    set h := fun x : V → Fin q ↦ f x - g (fun u : ↥U ↦ x u.1)
    have hp_g := poincare_of_entropic_factorization hν_prob hCLD hent g
    have hpg1 : spinVar ν g ≤ C_LD * spinDirichletEnergy ν (singleSiteContinuousGen ν) g :=
      hp_g.1.trans_eq hp_g.2
    have hEh2_nn : 0 ≤ spinExpect μ (fun x ↦ h x ^ 2) :=
      spinExpect_nonneg hμ.nonneg fun _ ↦ sq_nonneg _
    have hph : spinExpect μ (fun x ↦ h x ^ 2) ≤ C_LD * ((U.card : ℝ) *
        spinExpect μ (fun x ↦ h x ^ 2)) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right h1_le hEh2_nn
    rw [hf_var, hf_en, mul_add]
    exact add_le_add hpg1 hph
  have hrel_le : discRelaxationTime μ L_B ≤ C_LD := discRelaxationTime_le_of_poincare hCLD hpoin_μ
  have hgap_pos : 0 < spinSpectralGap μ L_B := by
    let f₀ : (V → Fin q) → ℝ := fun x ↦ g₀ (fun u : ↥U ↦ x u.1)
    have hh0 : ∀ σ : ↥U → Fin q, 0 < pinMass μ U σ →
        spinExpect (condSpinDist μ U σ) (fun _ ↦ (0 : ℝ)) = 0 := fun _ _ ↦ by
      simp [spinExpect_def]
    have hf₀_pos : 0 < markovVar μ f₀ := by
      have hf₀_eq : f₀ = fun x ↦ g₀ (fun u : ↥U ↦ x u.1) + (0 : ℝ) :=
        funext fun _ ↦ (add_zero _).symm
      rw [markovVar_eq_spinVar, hf₀_eq, spinVar_projU_add hμ U g₀ hh0]
      simpa [spinExpect_def] using hg₀
    have hgap_lb : 1 / C_LD ≤ spinSpectralGap μ L_B :=
      le_csInf ⟨_, f₀, hf₀_pos, rfl⟩ fun _ ⟨f, hf, hr⟩ ↦
        hr ▸ (div_le_div_iff₀ hCLD_pos hf).mpr (by rw [one_mul, mul_comm]; exact hpoin_μ f)
    exact lt_of_lt_of_le (div_pos one_pos hCLD_pos) hgap_lb
  exact ⟨hUinv_le, hpoin_μ, hrel_le, hgap_pos⟩

/-- **Non-degeneracy of buffered marginals (`lem:block-operator-spectral-gap`)**: when
`bufU G D` is nonempty, `3 ≤ q`, `D + 2 ≤ q`, and every component of `G[bufS G D]` is
tree-or-unicyclic, both `ν = marginalSpinDist μ (bufU G D)` and `μ` admit observables of strictly
positive variance, and `{x : Fin n → Fin q // 0 < μ x}` is nontrivial. -/
theorem exists_pos_spinVar_bufU {n D q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hq3 : 3 ≤ q) (hqD : D + 2 ≤ q) (hU : (bufU G D).Nonempty)
    (hcompTU : ∀ R : Finset (Fin n), IsInducedComponent G (bufS G D) R →
      ∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
        IsTreeOrUnicyclic (G.induce (R : Set (Fin n)))) :
    let μ := uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))
    let ν := marginalSpinDist μ (bufU G D)
    (∃ g : (↥(bufU G D) → Fin q) → ℝ, 0 < spinVar ν g) ∧
      (∃ f : (Fin n → Fin q) → ℝ, 0 < spinVar μ f) ∧
      Nontrivial {x : Fin n → Fin q // 0 < μ x} := by
  intro μ ν
  have hμ_prob : IsProbDist μ :=
    isProbDist_uniformListColoringDist_of_bufS_treeOrUnicyclic G hq3 (by omega) hcompTU
  have hν_prob : IsProbDist ν := isProbDist_marginalSpinDist hμ_prob (bufU G D)
  obtain ⟨u₀, hu₀⟩ := hU
  obtain ⟨τ₀, hτ₀⟩ := properListColorings_bufU_nonempty G (by omega : D + 1 ≤ q)
  have hτ₀_prop := mem_properListColorings.mp hτ₀
  let used : Finset (Fin q) := insert (τ₀ ⟨u₀, hu₀⟩)
    ((G.neighborFinset u₀ ∩ bufU G D).attach.image fun w ↦
      τ₀ ⟨w.1, (Finset.mem_inter.mp w.2).2⟩)
  have hused_le : used.card ≤ D + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      (Finset.card_image_le.trans (by
        rw [Finset.card_attach]
        exact (Finset.card_le_card Finset.inter_subset_left).trans
          (by rw [G.card_neighborFinset_eq_degree]; exact degree_le_of_mem_bufU hu₀))) 1)
  have hrem : ((Finset.univ : Finset (Fin q)) \ used).Nonempty := by
    rw [← Finset.card_pos]
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ used)
    rw [Finset.card_univ, Fintype.card_fin] at hs
    omega
  obtain ⟨c₁, hc₁⟩ := hrem
  obtain ⟨_, hc₁_not⟩ := Finset.mem_sdiff.mp hc₁
  have hc₁_ne : c₁ ≠ τ₀ ⟨u₀, hu₀⟩ := fun h ↦ hc₁_not (h ▸ Finset.mem_insert_self _ _)
  let τ₁ : ↥(bufU G D) → Fin q := Function.update τ₀ ⟨u₀, hu₀⟩ c₁
  have hτ₁ :
      τ₁ ∈ properListColorings (G.induce (bufU G D : Set (Fin n))) (fun _ ↦ Finset.univ) := by
    refine mem_properListColorings.mpr ⟨fun _ ↦ Finset.mem_univ _, fun a b hab ↦ ?_⟩
    by_cases ha : a = ⟨u₀, hu₀⟩
    · subst ha
      have hne : b ≠ ⟨u₀, hu₀⟩ := hab.ne'
      dsimp only [τ₁]
      rw [Function.update_self, Function.update_of_ne hne]
      intro heq
      apply hc₁_not
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨b.1, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset u₀ b.1).mpr hab, b.2⟩⟩, Finset.mem_attach _ _, heq.symm⟩)
    · by_cases hb : b = ⟨u₀, hu₀⟩
      · subst hb
        dsimp only [τ₁]
        rw [Function.update_of_ne ha, Function.update_self]
        intro heq
        apply hc₁_not
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨a.1, Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset u₀ a.1).mpr hab.symm, a.2⟩⟩, Finset.mem_attach _ _, heq⟩)
      · dsimp only [τ₁]
        rw [Function.update_of_ne ha, Function.update_of_ne hb]
        exact hτ₀_prop.2 a b hab
  have hτ_ne : τ₀ ≠ τ₁ := fun h ↦
    hc₁_ne.symm (by simpa [τ₁] using congrFun h ⟨u₀, hu₀⟩)
  obtain ⟨σ₀, hσ₀, hσ₀_ext⟩ := exists_properListColoring_extend_bufU G hq3 (by omega) hcompTU hτ₀
  obtain ⟨σ₁, hσ₁, hσ₁_ext⟩ := exists_properListColoring_extend_bufU G hq3 (by omega) hcompTU hτ₁
  have hμσ₀ : 0 < μ σ₀ := uniformListColoringDist_pos_iff.mpr hσ₀
  have hμσ₁ : 0 < μ σ₁ := uniformListColoringDist_pos_iff.mpr hσ₁
  have hσ_ne : σ₀ ≠ σ₁ := fun h ↦ hτ_ne (funext fun w ↦ by
    rw [← hσ₀_ext w, ← hσ₁_ext w, h])
  have hντ₀ : 0 < ν τ₀ := lt_of_lt_of_le hμσ₀ (Finset.single_le_sum
    (fun x _ ↦ hμ_prob.nonneg x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₀_ext⟩))
  have hντ₁ : 0 < ν τ₁ := lt_of_lt_of_le hμσ₁ (Finset.single_le_sum
    (fun x _ ↦ hμ_prob.nonneg x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₁_ext⟩))
  let g : (↥(bufU G D) → Fin q) → ℝ := fun τ ↦ if τ = τ₀ then 1 else 0
  have hg_pos : 0 < spinVar ν g := by
    rw [spinVar_eq_half_double_sum hν_prob]
    have hterm : 0 < ν τ₀ * ν τ₁ * (g τ₀ - g τ₁) ^ 2 := by
      have h1 : g τ₀ - g τ₁ = 1 := by simp [g, hτ_ne.symm]
      rw [h1, one_pow, mul_one]
      exact mul_pos hντ₀ hντ₁
    have hle : ν τ₀ * ν τ₁ * (g τ₀ - g τ₁) ^ 2 ≤
        ∑ x : ↥(bufU G D) → Fin q, ∑ y : ↥(bufU G D) → Fin q,
          ν x * ν y * (g x - g y) ^ 2 := by
      have hterm_nn (x y : ↥(bufU G D) → Fin q) : 0 ≤ ν x * ν y * (g x - g y) ^ 2 :=
        mul_nonneg (mul_nonneg (hν_prob.nonneg x) (hν_prob.nonneg y)) (sq_nonneg _)
      calc ν τ₀ * ν τ₁ * (g τ₀ - g τ₁) ^ 2
          ≤ ∑ y : ↥(bufU G D) → Fin q, ν τ₀ * ν y * (g τ₀ - g y) ^ 2 :=
            Finset.single_le_sum (f := fun y ↦ ν τ₀ * ν y * (g τ₀ - g y) ^ 2)
              (fun y _ ↦ hterm_nn τ₀ y) (Finset.mem_univ τ₁)
        _ ≤ ∑ x : ↥(bufU G D) → Fin q, ∑ y : ↥(bufU G D) → Fin q,
              ν x * ν y * (g x - g y) ^ 2 :=
            Finset.single_le_sum (f := fun x ↦ ∑ y, ν x * ν y * (g x - g y) ^ 2)
              (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hterm_nn x y) (Finset.mem_univ τ₀)
    linarith
  let f : (Fin n → Fin q) → ℝ := fun σ ↦ if σ = σ₀ then 1 else 0
  have hf_pos : 0 < spinVar μ f := by
    rw [spinVar_eq_half_double_sum hμ_prob]
    have hterm : 0 < μ σ₀ * μ σ₁ * (f σ₀ - f σ₁) ^ 2 := by
      have h1 : f σ₀ - f σ₁ = 1 := by simp [f, hσ_ne.symm]
      rw [h1, one_pow, mul_one]
      exact mul_pos hμσ₀ hμσ₁
    have hle : μ σ₀ * μ σ₁ * (f σ₀ - f σ₁) ^ 2 ≤
        ∑ x : Fin n → Fin q, ∑ y : Fin n → Fin q, μ x * μ y * (f x - f y) ^ 2 := by
      have hterm_nn (x y : Fin n → Fin q) : 0 ≤ μ x * μ y * (f x - f y) ^ 2 :=
        mul_nonneg (mul_nonneg (hμ_prob.nonneg x) (hμ_prob.nonneg y)) (sq_nonneg _)
      calc μ σ₀ * μ σ₁ * (f σ₀ - f σ₁) ^ 2
          ≤ ∑ y : Fin n → Fin q, μ σ₀ * μ y * (f σ₀ - f y) ^ 2 :=
            Finset.single_le_sum (f := fun y ↦ μ σ₀ * μ y * (f σ₀ - f y) ^ 2)
              (fun y _ ↦ hterm_nn σ₀ y) (Finset.mem_univ σ₁)
        _ ≤ ∑ x : Fin n → Fin q, ∑ y : Fin n → Fin q, μ x * μ y * (f x - f y) ^ 2 :=
            Finset.single_le_sum (f := fun x ↦ ∑ y, μ x * μ y * (f x - f y) ^ 2)
              (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hterm_nn x y) (Finset.mem_univ σ₀)
    linarith
  exact ⟨⟨g, hg_pos⟩, ⟨f, hf_pos⟩, ⟨⟨⟨σ₀, hμσ₀⟩, ⟨σ₁, hμσ₁⟩, Subtype.coe_ne_coe.mp hσ_ne⟩⟩⟩

end SpectralGapAndRelaxation

end Papers.arxiv_2610_25391
