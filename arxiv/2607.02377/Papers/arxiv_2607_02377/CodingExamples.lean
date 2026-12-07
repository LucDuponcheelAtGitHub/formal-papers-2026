module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianhua Zheng, Yang Xu, Yidan Chen, Haibin
   Kan, Guangyue Han, "Generalized Rank Weight and Extended Generalized Poset Weight Defined For
   Codes Over Rings: A Galois Connection Approach", arXiv:2607.02377 (v4),
   https://arxiv.org/abs/2607.02377. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2607_02377.GaloisDuality
public import TauCeti.InformationTheory.Coding.EuclideanDual
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic

/-!
# Coding-Theoretic Galois Connections and Dual Code Profiles (`arXiv:2607.02377v4`)

Formalization of Examples 2.1--2.5 in Section 2.1 of Jianhua Zheng, Yang Xu, Yidan Chen, Haibin
Kan, and Guangyue Han, *Generalized Rank Weight and Extended Generalized Poset Weight Defined For
Codes Over Rings: A Galois Connection Approach* (`arXiv:2607.02377v4`), proved under standard Lean
axioms on canonical carriers (`TauCeti.LinearCode`, `Submodule.euclideanDual`,
`TauCeti.subcodeSupport`, and `TauCeti.generalizedHammingWeight`).

## Main declarations

- **Coordinate-support subspaces and Hamming profiles**: `coordSubspace`, `finrank_coordSubspace`,
  `euclideanDual_coordSubspace`, `ghwMap`, `dlpMap`, `ghwMap_natCast_eq_generalizedHammingWeight`,
  `ghwMap_eq_sInf_coordSubspace`, `dlpMap_eq_sSup_le`, `isIntGaloisConnection_ghw_dlp`.
- **Generalized poset weights and poset profiles**: `gpwMap`, `posetProfileMap`,
  `gpwMap_eq_sInf_posetIdeals`, `posetProfileMap_eq_sSup_le`,
  `isIntGaloisConnection_gpw_posetProfile`, `gpwMap_eq_ghwMap_of_isAntichain`,
  `posetProfileMap_eq_dlpMap_of_isAntichain`.
- **Gabidulin rank-metric codes over arbitrary field extensions**: `IsExtClosedSubspace`,
  `extClosedOrderIso`, `finrank_extClosedOrderIso`, `euclideanDual_extClosedOrderIso`,
  `gabidulinClosure`, `gabidulinGRW`, `gabidulinDIP`, `isIntGaloisConnection_gabidulin`.
- **Delsarte matrix codes**: `matrixColSpace`, `matrixColSupport`, `matrixDelta`,
  `finrank_matrixDelta`, `delsarteGMW`, `delsarteDRP`, `isIntGaloisConnection_delsarte`.
- **Dual code identifications**: `delsarteDual`, `finrank_add_finrank_delsarteDual`,
  `delsarteDual_delsarteDual`, `delsarteDual_matrixDelta`,
  `posetProfileMap_orderDual_euclideanDual`, `gpwMap_orderDual_euclideanDual`,
  `dlpMap_euclideanDual`, `ghwMap_euclideanDual`, `gabidulinDIP_euclideanDual`,
  `gabidulinGRW_euclideanDual`, `delsarteDRP_delsarteDual`, `delsarteGMW_delsarteDual`.

## Source correspondence

- Section 2.1, Example 2.1: `coordSubspace`, `ghwMap`, `dlpMap`,
  `ghwMap_natCast_eq_generalizedHammingWeight`, `ghwMap_eq_sInf_coordSubspace`,
  `dlpMap_eq_sSup_le`, `isIntGaloisConnection_ghw_dlp`, `dlpMap_zero`, `dlpMap_step_le`.
- Section 2.1, Example 2.2: `gpwMap`, `posetProfileMap`, `gpwMap_eq_sInf_posetIdeals`,
  `posetProfileMap_eq_sSup_le`, `isIntGaloisConnection_gpw_posetProfile`, `posetProfileMap_zero`,
  `posetProfileMap_step_le`, `gpwMap_eq_ghwMap_of_isAntichain`,
  `posetProfileMap_eq_dlpMap_of_isAntichain`.
- Section 2.1, Example 2.3: `IsExtClosedSubspace`, `extClosedOrderIso`, `gabidulinClosure`,
  `gabidulinGRW`, `gabidulinDIP`, `gabidulinGRW_eq_sInf_extClosed`, `gabidulinDIP_eq_sSup_le`,
  `isIntGaloisConnection_gabidulin`, `gabidulinDIP_zero`, `gabidulinDIP_step_le`.
- Section 2.1, Example 2.4: `matrixColSpace`, `matrixColSupport`, `matrixDelta`, `delsarteGMW`,
  `delsarteDRP`, `delsarteGMW_eq_sInf_subspaces`, `delsarteDRP_eq_sSup_le`,
  `isIntGaloisConnection_delsarte`, `delsarteDRP_zero`, `delsarteDRP_step_le`.
- Section 2.1, Example 2.5(1)--(3): `posetProfileMap_orderDual_euclideanDual`,
  `gpwMap_orderDual_euclideanDual`, `dlpMap_euclideanDual`, `ghwMap_euclideanDual`,
  `gabidulinDIP_euclideanDual`, `gabidulinGRW_euclideanDual`, `delsarteDual`,
  `delsarteDRP_delsarteDual`, `delsarteGMW_delsarteDual`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02377

/-! ### Linear-algebraic, Euclidean-dual, and abstract Galois connection helpers -/

section LinearAlgebraFoundations

variable {K : Type*} [Field K]

private lemma finrank_inf_sub_le {V : Type*} [AddCommGroup V] [Module K V]
    (A : Submodule K V) {B₁ B₂ : Submodule K V} [FiniteDimensional K B₂] (hB : B₁ ≤ B₂) :
    Module.finrank K ↥(A ⊓ B₂) + Module.finrank K B₁ ≤
      Module.finrank K B₂ + Module.finrank K ↥(A ⊓ B₁) := by
  have : FiniteDimensional K ↥(A ⊓ B₂) := Submodule.finiteDimensional_of_le inf_le_right
  have : FiniteDimensional K B₁ := Submodule.finiteDimensional_of_le hB
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ B₂) B₁
  rw [inf_assoc, inf_of_le_right hB] at h1
  have h3 := Submodule.finrank_mono (sup_le (inf_le_right : A ⊓ B₂ ≤ B₂) hB)
  omega

private lemma exists_le_and_finrank_eq {V : Type*} [AddCommGroup V] [Module K V]
    (N : Submodule K V) {r : ℕ} (hr : r ≤ Module.finrank K N) :
    ∃ D ≤ N, Module.finrank K D = r := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := K) (M := N) hr
  refine ⟨(Submodule.span K (Set.range f)).map N.subtype, Submodule.map_subtype_le N _, ?_⟩
  rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card hf, Fintype.card_fin]

private lemma exists_ge_and_finrank_succ {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U : Submodule K V) (hU : Module.finrank K U < Module.finrank K V) :
    ∃ U' ≥ U, Module.finrank K U' = Module.finrank K U + 1 := by
  obtain ⟨v, hv⟩ := Submodule.exists_of_finrank_lt U hU
  have hv0 : v ≠ 0 := by rintro rfl; exact hv 1 one_ne_zero (by simp)
  have hdisj : U ⊓ Submodule.span K {v} = ⊥ := eq_bot_iff.mpr fun x ⟨hxU, hxv⟩ ↦ by
    rcases Submodule.mem_span_singleton.mp hxv with ⟨c, rfl⟩
    by_cases hc : c = 0; · simp [hc]
    exact False.elim (hv c hc hxU)
  refine ⟨U ⊔ Submodule.span K {v}, le_sup_left, ?_⟩
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span K {v})
  rwa [hdisj, finrank_bot, add_zero, finrank_span_singleton hv0] at h1

/-- Grassmann-orthogonal dimension identity for Euclidean duals on $K^{\iota}$:
$\dim(C^{\perp} \cap \Delta^{\perp}) + \dim(C) + \dim(\Delta) = |\iota| + \dim(C \cap \Delta)$. -/
theorem finrank_euclideanDual_inf_add {ι : Type*} [Fintype ι] (C Δ : Submodule K (ι → K)) :
    Module.finrank K ↥(Submodule.euclideanDual C ⊓ Submodule.euclideanDual Δ) +
      Module.finrank K C + Module.finrank K Δ =
      Fintype.card ι + Module.finrank K ↥(C ⊓ Δ) := by
  rw [← Submodule.euclideanDual_sup]
  have h1 := Submodule.finrank_add_finrank_euclideanDual (C ⊔ Δ)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq C Δ
  omega

end LinearAlgebraFoundations

section AbstractCodingGalois

variable {K V α : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Preorder α] {P : α → Prop} {sz : α → ℕ} {Δ : α → Submodule K V} {cl : Submodule K V → α}

private lemma coding_weight_eq_sInf_delta (C : Submodule K V) {m : ℕ}
    (hclP : ∀ D : Submodule K V, P (cl D))
    (hcl_le : ∀ (D : Submodule K V) (x : α), P x → (D ≤ Δ x ↔ cl D ≤ x))
    (hsz_mono : ∀ ⦃x y : α⦄, P x → P y → x ≤ y → sz x ≤ sz y)
    (hP_top : ∃ x₀, P x₀ ∧ sz x₀ = m ∧ Δ x₀ = ⊤)
    {r : ℤ} (hr : r ∈ Set.Icc 0 (Module.finrank K C : ℤ)) :
    sInf {(sz (cl D) : ℤ) | (D : Submodule K V) (_ : D ≤ C) (_ : (Module.finrank K D : ℤ) = r)} =
      sInf {(sz x : ℤ) | (x : α) (_ : P x) (_ : r ≤ (Module.finrank K ↥(C ⊓ Δ x) : ℤ))} := by
  rcases hr with ⟨hr0, hrk⟩; obtain ⟨r_nat, rfl⟩ := Int.eq_ofNat_of_zero_le hr0
  have hr_nat : r_nat ≤ Module.finrank K C := Int.ofNat_le.mp hrk
  set S₁ := {(sz (cl D) : ℤ) | (D : Submodule K V) (_ : D ≤ C)
    (_ : (Module.finrank K D : ℤ) = (r_nat : ℤ))}
  set S₂ := {(sz x : ℤ) | (x : α) (_ : P x) (_ : (r_nat : ℤ) ≤ (Module.finrank K ↥(C ⊓ Δ x) : ℤ))}
  have hbdd₁ : BddBelow S₁ := ⟨0, by rintro _ ⟨_, -, -, rfl⟩; exact Int.natCast_nonneg _⟩
  have hbdd₂ : BddBelow S₂ := ⟨0, by rintro _ ⟨_, -, -, rfl⟩; exact Int.natCast_nonneg _⟩
  rcases exists_le_and_finrank_eq C hr_nat with ⟨D₀, hD₀C, hD₀r⟩
  have hne₁ : S₁.Nonempty := ⟨_, D₀, hD₀C, by exact_mod_cast hD₀r, rfl⟩
  rcases hP_top with ⟨x₀, hx₀P, _, hx₀Δ⟩
  have hne₂ : S₂.Nonempty := ⟨_, x₀, hx₀P, by rw [hx₀Δ, inf_top_eq]; exact_mod_cast hr_nat, rfl⟩
  refine le_antisymm (le_csInf hne₂ ?_) (le_csInf hne₁ ?_)
  · rintro _ ⟨x, hxP, hrx, rfl⟩
    rcases exists_le_and_finrank_eq (C ⊓ Δ x) (Int.ofNat_le.mp hrx) with ⟨D, hDle, hDr⟩
    have hsz : (sz (cl D) : ℤ) ≤ (sz x : ℤ) :=
      Int.ofNat_le.mpr (hsz_mono (hclP D) hxP ((hcl_le D x hxP).mp (hDle.trans inf_le_right)))
    exact (csInf_le hbdd₁ ⟨D, hDle.trans inf_le_left, by exact_mod_cast hDr, rfl⟩).trans hsz
  · rintro _ ⟨D, hDC, hDr, rfl⟩
    have hle : D ≤ C ⊓ Δ (cl D) := le_inf hDC ((hcl_le D (cl D) (hclP D)).mpr le_rfl)
    have hfin : (r_nat : ℤ) ≤ (Module.finrank K ↥(C ⊓ Δ (cl D)) : ℤ) := by
      rw [← hDr]; exact_mod_cast Submodule.finrank_mono hle
    exact csInf_le hbdd₂ ⟨cl D, hclP D, hfin, rfl⟩

private lemma coding_profile_eq_sSup_le (C : Submodule K V) {m : ℕ}
    (hΔ_mono : ∀ ⦃x y : α⦄, P x → P y → x ≤ y → Δ x ≤ Δ y)
    (hP_bot : ∃ x_bot, P x_bot ∧ sz x_bot = 0 ∧ Δ x_bot = ⊥)
    (hstep_ext : ∀ x, P x → sz x < m → ∃ y, P y ∧ x ≤ y ∧ sz y = sz x + 1)
    {l : ℤ} (hl : l ∈ Set.Icc 0 (m : ℤ)) :
    sSup {(Module.finrank K ↥(C ⊓ Δ x) : ℤ) | (x : α) (_ : P x) (_ : (sz x : ℤ) = l)} =
      sSup {(Module.finrank K ↥(C ⊓ Δ x) : ℤ) | (x : α) (_ : P x) (_ : (sz x : ℤ) ≤ l)} := by
  rcases hl with ⟨hl0, hlm⟩; obtain ⟨l_nat, rfl⟩ := Int.eq_ofNat_of_zero_le hl0
  have hl_nat : l_nat ≤ m := Int.ofNat_le.mp hlm
  have hext_eq : ∀ x, P x → sz x ≤ l_nat → ∃ y, P y ∧ x ≤ y ∧ sz y = l_nat := by
    intro x hxP hxl; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hxl; clear hxl
    induction d generalizing x with
    | zero => exact ⟨x, hxP, le_rfl, by omega⟩
    | succ d ih =>
      rcases hstep_ext x hxP (by omega) with ⟨x', hx'P, hxx', hsz'⟩
      rcases ih x' hx'P (by omega) with ⟨y, hyP, hx'y, hszy⟩
      exact ⟨y, hyP, hxx'.trans hx'y, hszy⟩
  set T₁ := {(Module.finrank K ↥(C ⊓ Δ x) : ℤ) | (x : α) (_ : P x) (_ : (sz x : ℤ) = (l_nat : ℤ))}
  set T₂ := {(Module.finrank K ↥(C ⊓ Δ x) : ℤ) | (x : α) (_ : P x) (_ : (sz x : ℤ) ≤ (l_nat : ℤ))}
  have hbdd₂ : BddAbove T₂ := ⟨(Module.finrank K C : ℤ), by
    rintro _ ⟨x, -, -, rfl⟩; exact_mod_cast Submodule.finrank_mono (inf_le_left : C ⊓ Δ x ≤ C)⟩
  have hsub : T₁ ⊆ T₂ := by rintro _ ⟨x, hxP, hsz, rfl⟩; exact ⟨x, hxP, hsz.le, rfl⟩
  rcases hP_bot with ⟨x_bot, hbotP, hbotsz, _⟩
  rcases hext_eq x_bot hbotP (by omega) with ⟨y₀, hy₀P, _, hy₀sz⟩
  have hne₁ : T₁.Nonempty := ⟨_, y₀, hy₀P, by exact_mod_cast hy₀sz, rfl⟩
  refine le_antisymm (csSup_le_csSup hbdd₂ hne₁ hsub) (csSup_le (hne₁.mono hsub) ?_)
  rintro _ ⟨x, hxP, hsz, rfl⟩
  rcases hext_eq x hxP (Int.ofNat_le.mp hsz) with ⟨y, hyP, hxy, hszy⟩
  have hle : (Module.finrank K ↥(C ⊓ Δ x) : ℤ) ≤ (Module.finrank K ↥(C ⊓ Δ y) : ℤ) :=
    Int.ofNat_le.mpr (Submodule.finrank_mono (inf_le_inf_left C (hΔ_mono hxP hyP hxy)))
  exact hle.trans (le_csSup (hbdd₂.mono hsub) ⟨y, hyP, by exact_mod_cast hszy, rfl⟩)

private lemma coding_isIntGaloisConnection (C : Submodule K V) {m w : ℕ}
    (hclP : ∀ D : Submodule K V, P (cl D))
    (hcl_le : ∀ (D : Submodule K V) (x : α), P x → (D ≤ Δ x ↔ cl D ≤ x))
    (hsz_mono : ∀ ⦃x y : α⦄, P x → P y → x ≤ y → sz x ≤ sz y)
    (hΔ_mono : ∀ ⦃x y : α⦄, P x → P y → x ≤ y → Δ x ≤ Δ y) (hsz_le_m : ∀ x, P x → sz x ≤ m)
    (hP_bot : ∃ x_bot, P x_bot ∧ sz x_bot = 0 ∧ Δ x_bot = ⊥)
    (hP_top : ∃ x₀, P x₀ ∧ sz x₀ = m ∧ Δ x₀ = ⊤)
    (hstep_ext : ∀ x, P x → sz x < m → ∃ y, P y ∧ x ≤ y ∧ sz y = sz x + 1)
    (hstep_trunc : ∀ x, P x → 0 < sz x → ∃ y, P y ∧ y ≤ x ∧ sz x = sz y + 1)
    (hfinrank_Δ : ∀ x, P x → Module.finrank K (Δ x) = w * sz x) (φ ψ : ℤ → ℤ)
    (hφ : ∀ r, φ r = sInf {(sz (cl D) : ℤ) | (D : Submodule K V) (_ : D ≤ C)
      (_ : (Module.finrank K D : ℤ) = r)})
    (hψ : ∀ l, ψ l = sSup {(Module.finrank K ↥(C ⊓ Δ x) : ℤ) | (x : α) (_ : P x)
      (_ : (sz x : ℤ) = l)}) :
    (∀ r ∈ Set.Icc 0 (Module.finrank K C : ℤ), φ r =
      sInf {(sz x : ℤ) | (x : α) (_ : P x) (_ : r ≤ (Module.finrank K ↥(C ⊓ Δ x) : ℤ))}) ∧
    (∀ l ∈ Set.Icc 0 (m : ℤ), ψ l =
      sSup {(Module.finrank K ↥(C ⊓ Δ x) : ℤ) | (x : α) (_ : P x) (_ : (sz x : ℤ) ≤ l)}) ∧
    IsIntGaloisConnection (Set.Icc 0 (Module.finrank K C : ℤ)) (Set.Icc 0 (m : ℤ)) φ ψ ∧
    ψ 0 = 0 ∧
    (∀ l ∈ Set.Icc 1 (m : ℤ), ψ l - ψ (l - 1) ≤ (w : ℤ)) := by
  have hφ2 : ∀ r ∈ Set.Icc 0 (Module.finrank K C : ℤ), φ r =
      sInf {(sz x : ℤ) | (x : α) (_ : P x) (_ : r ≤ (Module.finrank K ↥(C ⊓ Δ x) : ℤ))} :=
    fun r hr ↦ (hφ r).trans (coding_weight_eq_sInf_delta C hclP hcl_le hsz_mono hP_top hr)
  have hψ2 : ∀ l ∈ Set.Icc 0 (m : ℤ), ψ l =
      sSup {(Module.finrank K ↥(C ⊓ Δ x) : ℤ) | (x : α) (_ : P x) (_ : (sz x : ℤ) ≤ l)} :=
    fun l hl ↦ (hψ l).trans (coding_profile_eq_sSup_le C hΔ_mono hP_bot hstep_ext hl)
  have hS_ne : ∀ r ∈ Set.Icc 0 (Module.finrank K C : ℤ),
      {(sz x : ℤ) | (x : α) (_ : P x) (_ : r ≤ (Module.finrank K ↥(C ⊓ Δ x) : ℤ))}.Nonempty :=
    fun r ⟨_, hrk⟩ ↦ let ⟨x₀, hx₀P, _, hx₀Δ⟩ := hP_top
      ⟨_, x₀, hx₀P, by rwa [hx₀Δ, inf_top_eq], rfl⟩
  have hS_bdd : ∀ r : ℤ, BddBelow {(sz x : ℤ) | (x : α) (_ : P x)
      (_ : r ≤ (Module.finrank K ↥(C ⊓ Δ x) : ℤ))} :=
    fun _ ↦ ⟨0, by rintro _ ⟨_, -, -, rfl⟩; exact Int.natCast_nonneg _⟩
  have hT_ne : ∀ l ∈ Set.Icc 0 (m : ℤ),
      {(Module.finrank K ↥(C ⊓ Δ x) : ℤ) | (x : α) (_ : P x) (_ : (sz x : ℤ) ≤ l)}.Nonempty :=
    fun l ⟨hl0, _⟩ ↦ let ⟨x_bot, hbotP, hbotsz, _⟩ := hP_bot
      ⟨_, x_bot, hbotP, by rw [hbotsz]; exact hl0, rfl⟩
  have hT_bdd : ∀ l : ℤ, BddAbove {(Module.finrank K ↥(C ⊓ Δ x) : ℤ) | (x : α) (_ : P x)
      (_ : (sz x : ℤ) ≤ l)} := fun _ ↦ ⟨(Module.finrank K C : ℤ), by
    rintro _ ⟨x, -, -, rfl⟩; exact_mod_cast Submodule.finrank_mono (inf_le_left : C ⊓ Δ x ≤ C)⟩
  have hgc :
      IsIntGaloisConnection (Set.Icc 0 (Module.finrank K C : ℤ)) (Set.Icc 0 (m : ℤ)) φ ψ := by
    rw [isIntGaloisConnection_iff]
    refine ⟨fun r hr ↦ ?_, fun l hl ↦ ?_, fun r hr l hl ↦ ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩⟩
    · rw [hφ2 r hr]; rcases Int.csInf_mem (hS_ne r hr) (hS_bdd r) with ⟨x, hxP, _, hsz⟩
      exact hsz ▸ ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (hsz_le_m x hxP)⟩
    · rw [hψ2 l hl]; rcases Int.csSup_mem (hT_ne l hl) (hT_bdd l) with ⟨x, _, _, hdim⟩
      exact hdim ▸ ⟨Int.natCast_nonneg _,
        Int.ofNat_le.mpr (Submodule.finrank_mono (inf_le_left : C ⊓ Δ x ≤ C))⟩
    · rw [hφ2 r hr] at hle; rw [hψ2 l hl]
      rcases Int.csInf_mem (hS_ne r hr) (hS_bdd r) with ⟨x, hxP, hrx, hsz⟩
      exact hrx.trans (le_csSup (hT_bdd l) ⟨x, hxP, hsz.le.trans hle, rfl⟩)
    · rw [hψ2 l hl] at hle; rw [hφ2 r hr]
      rcases Int.csSup_mem (hT_ne l hl) (hT_bdd l) with ⟨x, hxP, hxl, hdim⟩
      exact (csInf_le (hS_bdd r) ⟨x, hxP, hle.trans hdim.ge, rfl⟩).trans hxl
  refine ⟨hφ2, hψ2, hgc, ?_, fun l ⟨hl1, hlm⟩ ↦ ?_⟩
  · have h0m : (0 : ℤ) ∈ Set.Icc 0 (m : ℤ) := ⟨le_rfl, Int.natCast_nonneg m⟩
    rcases hgc.mapsTo_right h0m with ⟨hψ0_ge, _⟩
    have hψ0_le : ψ 0 ≤ 0 := by
      rw [hψ2 0 h0m]; apply csSup_le (hT_ne 0 h0m); rintro _ ⟨x, hxP, hsz0, rfl⟩
      have hdimΔ : Module.finrank K (Δ x) = 0 := by
        rw [hfinrank_Δ x hxP, show sz x = 0 by omega, mul_zero]
      have := Submodule.finrank_mono (inf_le_right : C ⊓ Δ x ≤ Δ x); omega
    omega
  · have hlm0 : l ∈ Set.Icc 0 (m : ℤ) := ⟨by omega, hlm⟩
    have hlm1 : l - 1 ∈ Set.Icc 0 (m : ℤ) := ⟨by omega, by omega⟩
    rw [hψ2 l hlm0]; apply sub_le_iff_le_add'.mpr; apply csSup_le (hT_ne l hlm0)
    rintro _ ⟨x, hxP, hszl, rfl⟩
    by_cases hsz_lt : (sz x : ℤ) ≤ l - 1
    · have hle : (Module.finrank K ↥(C ⊓ Δ x) : ℤ) ≤ ψ (l - 1) := by
        rw [hψ2 (l - 1) hlm1]; exact le_csSup (hT_bdd (l - 1)) ⟨x, hxP, hsz_lt, rfl⟩
      omega
    · rcases hstep_trunc x hxP (by omega) with ⟨y, hyP, hyx, hsz_xy⟩
      have hstep_dim := finrank_inf_sub_le C (hΔ_mono hyP hxP hyx)
      rw [hfinrank_Δ x hxP, hfinrank_Δ y hyP, hsz_xy, show w * (sz y + 1) = w * sz y + w by ring]
        at hstep_dim
      have hyle : (Module.finrank K ↥(C ⊓ Δ y) : ℤ) ≤ ψ (l - 1) := by
        rw [hψ2 (l - 1) hlm1]; exact le_csSup (hT_bdd (l - 1)) ⟨y, hyP, by omega, rfl⟩
      omega

private lemma coding_dualProfile_eq {β : Type*}
    {P' : β → Prop} {sz' : β → ℕ} {Δ' : β → Submodule K V} (C C' : Submodule K V) {m w : ℕ}
    (hP_bot : ∃ x_bot, P x_bot ∧ sz x_bot = 0)
    (hstep_ext : ∀ x, P x → sz x < m → ∃ y, P y ∧ x ≤ y ∧ sz y = sz x + 1)
    (compl : α → β) (uncompl : β → α)
    (hcompl : ∀ x, P x → P' (compl x) ∧ sz x ≤ m ∧ sz' (compl x) = m - sz x ∧
      Module.finrank K ↥(C' ⊓ Δ' (compl x)) + Module.finrank K C =
        w * (m - sz x) + Module.finrank K ↥(C ⊓ Δ x))
    (huncompl : ∀ y, P' y → P (uncompl y) ∧ compl (uncompl y) = y) {ψ ψ' : ℤ → ℤ}
    (hψ : ∀ t, ψ t = sSup {(Module.finrank K ↥(C ⊓ Δ x) : ℤ) | (x : α) (_ : P x)
      (_ : (sz x : ℤ) = t)})
    (hψ' : ∀ t, ψ' t = sSup {(Module.finrank K ↥(C' ⊓ Δ' y) : ℤ) | (y : β) (_ : P' y)
      (_ : (sz' y : ℤ) = t)}) {l : ℤ} (hl : l ∈ Set.Icc 0 (m : ℤ)) :
    ψ' l = dualProfile (m : ℤ) (w : ℤ) (Module.finrank K C : ℤ) ψ l := by
  rcases hl with ⟨hl0, hlm⟩; obtain ⟨l_nat, rfl⟩ := Int.eq_ofNat_of_zero_le hl0
  have hl_nat : l_nat ≤ m := Int.ofNat_le.mp hlm
  have hext_eq : ∀ n ≤ m, ∃ x, P x ∧ sz x = n := fun n hn ↦ by
    rcases hP_bot with ⟨x_bot, hbotP, hbotsz⟩
    induction n with
    | zero => exact ⟨x_bot, hbotP, hbotsz⟩
    | succ n ih =>
      rcases ih (by omega) with ⟨x, hxP, _⟩
      rcases hstep_ext x hxP (by omega) with ⟨y, hyP, _, _⟩
      exact ⟨y, hyP, by omega⟩
  set S := {(Module.finrank K ↥(C ⊓ Δ x) : ℤ) | (x : α) (_ : P x)
    (_ : (sz x : ℤ) = (m : ℤ) - (l_nat : ℤ))}
  set S' := {(Module.finrank K ↥(C' ⊓ Δ' y) : ℤ) | (y : β) (_ : P' y)
    (_ : (sz' y : ℤ) = (l_nat : ℤ))}
  have hbdd : BddAbove S := ⟨(Module.finrank K C : ℤ), by
    rintro _ ⟨x, -, -, rfl⟩; exact_mod_cast Submodule.finrank_mono (inf_le_left : C ⊓ Δ x ≤ C)⟩
  have hbdd' : BddAbove S' := ⟨(Module.finrank K C' : ℤ), by
    rintro _ ⟨y, -, -, rfl⟩; exact_mod_cast Submodule.finrank_mono (inf_le_left : C' ⊓ Δ' y ≤ C')⟩
  rcases hext_eq (m - l_nat) (by omega) with ⟨x₀, hx₀P, hx₀sz⟩
  rcases hcompl x₀ hx₀P with ⟨hy₀P, _, hy₀sz, _⟩
  have hne : S.Nonempty := ⟨_, x₀, hx₀P, by omega, rfl⟩
  have hne' : S'.Nonempty := ⟨_, compl x₀, hy₀P, by omega, rfl⟩
  rw [hψ' (l_nat : ℤ), dualProfile_apply, hψ ((m : ℤ) - (l_nat : ℤ))]
  change sSup S' = sSup S + (w : ℤ) * (l_nat : ℤ) - (Module.finrank K C : ℤ)
  apply le_antisymm
  · apply csSup_le hne'; rintro _ ⟨y, hyP, hysz, rfl⟩
    rcases huncompl y hyP with ⟨hxP, hcy⟩
    rcases hcompl (uncompl y) hxP with ⟨_, hxle, hysz', hdim⟩
    rw [hcy] at hysz' hdim
    have hx_le := le_csSup hbdd ⟨uncompl y, hxP, by omega, rfl⟩
    rw [show m - sz (uncompl y) = l_nat by omega] at hdim
    have hdimZ : (Module.finrank K ↥(C' ⊓ Δ' y) : ℤ) + (Module.finrank K C : ℤ) =
        (w : ℤ) * (l_nat : ℤ) + (Module.finrank K ↥(C ⊓ Δ (uncompl y)) : ℤ) := by
      exact_mod_cast hdim
    linarith
  · suffices h : sSup S ≤ sSup S' - (w : ℤ) * (l_nat : ℤ) + (Module.finrank K C : ℤ) by linarith
    apply csSup_le hne; rintro _ ⟨x, hxP, hxsz, rfl⟩
    rcases hcompl x hxP with ⟨hyP, _, hysz, hdim⟩
    have hy_le := le_csSup hbdd' ⟨compl x, hyP, by omega, rfl⟩
    rw [show m - sz x = l_nat by omega] at hdim
    have hdimZ : (Module.finrank K ↥(C' ⊓ Δ' (compl x)) : ℤ) + (Module.finrank K C : ℤ) =
        (w : ℤ) * (l_nat : ℤ) + (Module.finrank K ↥(C ⊓ Δ x) : ℤ) := by exact_mod_cast hdim
    linarith

private lemma coding_dual_gc_and_weight {k k' m w : ℕ} {φ ψ φ' ψ' : ℤ → ℤ}
    (hgc : IsIntGaloisConnection (Set.Icc 0 (k : ℤ)) (Set.Icc 0 (m : ℤ)) φ ψ)
    (hψ0 : ψ 0 = 0) (hstep : ∀ l ∈ Set.Icc 1 (m : ℤ), ψ l - ψ (l - 1) ≤ (w : ℤ))
    (hgc' : IsIntGaloisConnection (Set.Icc 0 (k' : ℤ)) (Set.Icc 0 (m : ℤ)) φ' ψ')
    (hk' : k + k' = w * m)
    (hψ' : ∀ l ∈ Set.Icc 0 (m : ℤ), ψ' l = dualProfile (m : ℤ) (w : ℤ) (k : ℤ) ψ l) :
    IsIntGaloisConnection (Set.Icc 0 ((w : ℤ) * (m : ℤ) - (k : ℤ))) (Set.Icc 0 (m : ℤ))
      φ' (dualProfile (m : ℤ) (w : ℤ) (k : ℤ) ψ) ∧
    Set.EqOn φ' (dualWeight (m : ℤ) (w : ℤ) (k : ℤ) ψ)
      (Set.Icc 0 ((w : ℤ) * (m : ℤ) - (k : ℤ))) := by
  have hk'Z : (k' : ℤ) = (w : ℤ) * (m : ℤ) - (k : ℤ) := by
    have hZ : (k : ℤ) + (k' : ℤ) = (w : ℤ) * (m : ℤ) := by exact_mod_cast hk'
    linarith
  rw [hk'Z] at hgc'
  have hgc_dual : IsIntGaloisConnection (Set.Icc 0 ((w : ℤ) * (m : ℤ) - (k : ℤ)))
      (Set.Icc 0 (m : ℤ)) φ' (dualProfile (m : ℤ) (w : ℤ) (k : ℤ) ψ) := by
    rw [isIntGaloisConnection_iff]
    refine ⟨hgc'.mapsTo_left, fun l hl ↦ hψ' l hl ▸ hgc'.mapsTo_right hl, fun c hc l hl ↦ ?_⟩
    rw [← hψ' l hl]; exact hgc'.le_iff_le hc hl
  exact ⟨hgc_dual, eqOn_dualWeight_of_isIntGaloisConnection (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) hgc hψ0 hstep hgc_dual⟩

end AbstractCodingGalois

/-! ### Coordinate-support subspaces and generalized Hamming weights -/

section HammingGalois

/-- The coordinate-support submodule $\delta(J) = \{\alpha \in F^{\Omega} \mid
\forall i \notin J, \alpha_i = 0\}$. -/
def coordSubspace (F : Type*) [Semiring F] {Ω : Type*} (J : Set Ω) : Submodule F (Ω → F) where
  carrier := {α : Ω → F | ∀ i ∉ J, α i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hα i hi := by simp [hα i hi]
theorem coordSubspace_def (F : Type*) [Semiring F] {Ω : Type*} (J : Set Ω) :
    (coordSubspace F J : Set (Ω → F)) = {α : Ω → F | ∀ i ∉ J, α i = 0} := by rfl
@[simp, grind =] theorem mem_coordSubspace {F : Type*} [Semiring F] {Ω : Type*} {J : Set Ω}
    {α : Ω → F} : α ∈ coordSubspace F J ↔ ∀ i ∉ J, α i = 0 := Iff.rfl
@[simp] theorem coordSubspace_empty (F : Type*) [Semiring F] {Ω : Type*} :
    coordSubspace F (∅ : Set Ω) = ⊥ := by ext α; simp [funext_iff]
@[simp] theorem coordSubspace_univ (F : Type*) [Semiring F] {Ω : Type*} :
    coordSubspace F (Set.univ : Set Ω) = ⊤ := by ext α; simp
theorem coordSubspace_mono (F : Type*) [Semiring F] {Ω : Type*} {J₁ J₂ : Set Ω} (h : J₁ ⊆ J₂) :
    coordSubspace F J₁ ≤ coordSubspace F J₂ := fun _ hα i hi ↦ hα i (fun h1 ↦ hi (h h1))
theorem le_coordSubspace_iff_subcodeSupport_subset {F Ω : Type*} [Semiring F]
    {D : TauCeti.LinearCode F Ω} {J : Set Ω} :
    D ≤ coordSubspace F J ↔ TauCeti.subcodeSupport D ⊆ J :=
  TauCeti.subcodeSupport_subset_iff.symm

/-- The dimension of $\delta(J) \subseteq F^{\Omega}$ over a field $F$ equals $|J|$. -/
theorem finrank_coordSubspace (F : Type*) [Field F] {Ω : Type*} [Finite Ω] (J : Set Ω) :
    Module.finrank F (coordSubspace F J) = J.ncard := by
  classical
  let _ := Fintype.ofFinite Ω
  let e : (↥J → F) ≃ₗ[F] coordSubspace F J :=
    { toFun := fun f ↦ ⟨fun i ↦ if h : i ∈ J then f ⟨i, h⟩ else 0, fun i hi ↦ by simp [hi]⟩
      invFun := fun α j ↦ α.1 j.1
      left_inv := fun f ↦ by ext ⟨j, hj⟩; simp [hj]
      right_inv := fun α ↦ by ext i; by_cases hi : i ∈ J <;> simp [hi, α.2 i]
      map_add' := fun f g ↦ by ext i; by_cases hi : i ∈ J <;> simp [hi]
      map_smul' := fun c f ↦ by ext i; by_cases hi : i ∈ J <;> simp [hi] }
  rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Set.ncard_eq_toFinset_card',
    Set.toFinset_card]

/-- The Euclidean dual of $\delta(J)$ is $\delta(\Omega \setminus J)$. -/
@[simp] theorem euclideanDual_coordSubspace {F Ω : Type*} [CommSemiring F] [Fintype Ω]
    (J : Set Ω) :
    Submodule.euclideanDual (coordSubspace F J) = coordSubspace F (Set.univ \ J) := by
  classical
  ext y
  simp only [Submodule.mem_euclideanDual, mem_coordSubspace, Set.mem_sdiff, Set.mem_univ,
    true_and, not_not]
  refine ⟨fun hy i hiJ ↦ ?_, fun hy x hx ↦ Finset.sum_eq_zero fun i _ ↦ ?_⟩
  · have he : Pi.single i (1 : F) ∈ coordSubspace F J := fun k hk ↦ by
      simp [show k ≠ i from fun h ↦ hk (h ▸ hiJ)]
    simpa using hy (Pi.single i 1) he
  · by_cases hi : i ∈ J <;> simp [hi, hy i, hx i]

/-- Generalized Hamming weight map $\mathbf{d}_r(C)$ on integer arguments $r \in \mathbb{Z}$. -/
noncomputable def ghwMap {F Ω : Type*} [Field F] (C : TauCeti.LinearCode F Ω) (r : ℤ) : ℤ :=
  sInf {((TauCeti.subcodeSupport D).ncard : ℤ) |
    (D : TauCeti.LinearCode F Ω) (_ : D ≤ C) (_ : (Module.finrank F D : ℤ) = r)}
theorem ghwMap_def {F Ω : Type*} [Field F] (C : TauCeti.LinearCode F Ω) :
    ghwMap C = fun r ↦ sInf {((TauCeti.subcodeSupport D).ncard : ℤ) |
      (D : TauCeti.LinearCode F Ω) (_ : D ≤ C) (_ : (Module.finrank F D : ℤ) = r)} := by rfl
theorem ghwMap_apply {F Ω : Type*} [Field F] (C : TauCeti.LinearCode F Ω) (r : ℤ) :
    ghwMap C r = sInf {((TauCeti.subcodeSupport D).ncard : ℤ) |
      (D : TauCeti.LinearCode F Ω) (_ : D ≤ C) (_ : (Module.finrank F D : ℤ) = r)} := by rfl

/-- The dimension/length profile $\mathbf{K}_l(C)$ on integer arguments $l \in \mathbb{Z}$. -/
noncomputable def dlpMap {F Ω : Type*} [Field F] (C : TauCeti.LinearCode F Ω) (l : ℤ) : ℤ :=
  sSup {(Module.finrank F ↥(C ⊓ coordSubspace F J) : ℤ) | (J : Set Ω) (_ : (J.ncard : ℤ) = l)}
theorem dlpMap_def {F Ω : Type*} [Field F] (C : TauCeti.LinearCode F Ω) :
    dlpMap C = fun l ↦ sSup {(Module.finrank F ↥(C ⊓ coordSubspace F J) : ℤ) |
      (J : Set Ω) (_ : (J.ncard : ℤ) = l)} := by rfl
theorem dlpMap_apply {F Ω : Type*} [Field F] (C : TauCeti.LinearCode F Ω) (l : ℤ) :
    dlpMap C l = sSup {(Module.finrank F ↥(C ⊓ coordSubspace F J) : ℤ) |
      (J : Set Ω) (_ : (J.ncard : ℤ) = l)} := by rfl

/-- On valid natural-number indices $0 \le r \le \dim_F(C)$, `ghwMap` agrees with
`TauCeti.generalizedHammingWeight`. -/
theorem ghwMap_natCast_eq_generalizedHammingWeight {F Ω : Type*} [Field F] [Finite Ω]
    (C : TauCeti.LinearCode F Ω) {r : ℕ} (hr : r ≤ Module.finrank F C) :
    ghwMap C (r : ℤ) = (TauCeti.generalizedHammingWeight C r : ℤ) := by
  rw [ghwMap_apply]
  set S := {((TauCeti.subcodeSupport D).ncard : ℤ) |
    (D : TauCeti.LinearCode F Ω) (_ : D ≤ C) (_ : (Module.finrank F D : ℤ) = (r : ℤ))}
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨_, -, -, rfl⟩; exact Int.natCast_nonneg _⟩
  obtain ⟨D₀, hD₀C, hD₀r, hD₀w⟩ := TauCeti.exists_subcode_ncard_subcodeSupport_eq C hr
  have hmem₀ : (TauCeti.generalizedHammingWeight C r : ℤ) ∈ S :=
    ⟨D₀, hD₀C, by exact_mod_cast hD₀r, by exact_mod_cast hD₀w⟩
  refine le_antisymm (csInf_le hbdd hmem₀) (le_csInf ⟨_, hmem₀⟩ fun _ ⟨D, hDC, hDr, h⟩ ↦ h ▸ ?_)
  exact_mod_cast TauCeti.generalizedHammingWeight_le_ncard_subcodeSupport hDC (Int.ofNat.inj hDr)

private lemma exists_set_superset_ncard_succ {Ω : Type*} [Fintype Ω] {J : Set Ω}
    (hlt : J.ncard < Fintype.card Ω) : ∃ J' : Set Ω, J ⊆ J' ∧ J'.ncard = J.ncard + 1 := by
  have hne : (Set.univ \ J).Nonempty := Set.nonempty_of_ncard_ne_zero (by
    rw [Set.ncard_sdiff (Set.subset_univ J), Set.ncard_univ, Nat.card_eq_fintype_card]; omega)
  rcases hne with ⟨a, -, haJ⟩
  exact ⟨insert a J, Set.subset_insert a J, Set.ncard_insert_of_notMem haJ⟩
private lemma exists_set_subset_ncard_pred {Ω : Type*} [Finite Ω] {J : Set Ω}
    (hpos : 0 < J.ncard) : ∃ J' : Set Ω, J' ⊆ J ∧ J.ncard = J'.ncard + 1 := by
  rcases Set.nonempty_of_ncard_ne_zero (Nat.pos_iff_ne_zero.mp hpos) with ⟨a, haJ⟩
  exact ⟨J \ {a}, Set.sdiff_subset, (Set.ncard_sdiff_singleton_add_one haJ).symm⟩

private lemma hamming_galois_bundle {F Ω : Type*} [Field F] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) :
    (∀ r ∈ Set.Icc 0 (Module.finrank F C : ℤ), ghwMap C r =
      sInf {(J.ncard : ℤ) | (J : Set Ω) (_ : True)
        (_ : r ≤ (Module.finrank F ↥(C ⊓ coordSubspace F J) : ℤ))}) ∧
    (∀ l ∈ Set.Icc 0 (Fintype.card Ω : ℤ), dlpMap C l =
      sSup {(Module.finrank F ↥(C ⊓ coordSubspace F J) : ℤ) | (J : Set Ω) (_ : True)
        (_ : (J.ncard : ℤ) ≤ l)}) ∧
    IsIntGaloisConnection (Set.Icc 0 (Module.finrank F C : ℤ))
      (Set.Icc 0 (Fintype.card Ω : ℤ)) (ghwMap C) (dlpMap C) ∧
    dlpMap C 0 = 0 ∧
    (∀ l ∈ Set.Icc 1 (Fintype.card Ω : ℤ), dlpMap C l - dlpMap C (l - 1) ≤ 1) := by
  have huniv : (Set.univ : Set Ω).ncard = Fintype.card Ω :=
    (Set.ncard_univ Ω).trans Nat.card_eq_fintype_card
  exact coding_isIntGaloisConnection (K := F) (V := Ω → F) (α := Set Ω) (P := fun _ ↦ True)
    (sz := Set.ncard) (Δ := coordSubspace F) (cl := TauCeti.subcodeSupport) C (fun _ ↦ trivial)
    (fun _ _ _ ↦ le_coordSubspace_iff_subcodeSupport_subset)
    (fun _ _ _ _ h ↦ Set.ncard_le_ncard h (Set.toFinite _))
    (fun _ _ _ _ h ↦ coordSubspace_mono F h)
    (fun J _ ↦ (Set.ncard_le_ncard (Set.subset_univ J) (Set.toFinite _)).trans_eq huniv)
    ⟨∅, trivial, Set.ncard_empty Ω, coordSubspace_empty F⟩
    ⟨Set.univ, trivial, huniv, coordSubspace_univ F⟩
    (fun _ _ hlt ↦ let ⟨J', hs, hc⟩ := exists_set_superset_ncard_succ hlt; ⟨J', trivial, hs, hc⟩)
    (fun _ _ hpos ↦ let ⟨J', hs, hc⟩ := exists_set_subset_ncard_pred hpos; ⟨J', trivial, hs, hc⟩)
    (fun J _ ↦ (finrank_coordSubspace F J).trans (one_mul J.ncard).symm) (ghwMap C) (dlpMap C)
    (ghwMap_apply C) (fun _ ↦ by simp only [dlpMap_apply, exists_true_left])

/-- Coordinate-subspace characterization of the $r$-th generalized Hamming weight for
$r \in [0, \dim_F(C)]$. -/
theorem ghwMap_eq_sInf_coordSubspace {F Ω : Type*} [Field F] [Finite Ω]
    (C : TauCeti.LinearCode F Ω) {r : ℤ} (hr : r ∈ Set.Icc 0 (Module.finrank F C : ℤ)) :
    ghwMap C r = sInf {(J.ncard : ℤ) | (J : Set Ω)
      (_ : r ≤ (Module.finrank F ↥(C ⊓ coordSubspace F J) : ℤ))} := by
  let _ := Fintype.ofFinite Ω
  have h := (hamming_galois_bundle C).1 r hr
  simp only [exists_true_left] at h; exact h

/-- Inequality-bounded characterization of the $l$-th dimension/length profile for
$l \in [0, |\Omega|]$. -/
theorem dlpMap_eq_sSup_le {F Ω : Type*} [Field F] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) {l : ℤ} (hl : l ∈ Set.Icc 0 (Fintype.card Ω : ℤ)) :
    dlpMap C l = sSup {(Module.finrank F ↥(C ⊓ coordSubspace F J) : ℤ) |
      (J : Set Ω) (_ : (J.ncard : ℤ) ≤ l)} := by
  have h := (hamming_galois_bundle C).2.1 l hl
  simp only [exists_true_left] at h; exact h

theorem isIntGaloisConnection_ghw_dlp {F Ω : Type*} [Field F] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) :
    IsIntGaloisConnection (Set.Icc 0 (Module.finrank F C : ℤ)) (Set.Icc 0 (Fintype.card Ω : ℤ))
      (ghwMap C) (dlpMap C) := (hamming_galois_bundle C).2.2.1
@[simp] theorem dlpMap_zero {F Ω : Type*} [Field F] [Finite Ω]
    (C : TauCeti.LinearCode F Ω) : dlpMap C 0 = 0 := by
  let _ := Fintype.ofFinite Ω; exact (hamming_galois_bundle C).2.2.2.1
theorem dlpMap_step_le {F Ω : Type*} [Field F] [Fintype Ω] (C : TauCeti.LinearCode F Ω) {l : ℤ}
    (hl : l ∈ Set.Icc 1 (Fintype.card Ω : ℤ)) :
    dlpMap C l - dlpMap C (l - 1) ≤ 1 := (hamming_galois_bundle C).2.2.2.2 l hl

end HammingGalois

/-! ### Generalized poset weights and poset profiles -/

section PosetGalois

theorem le_coordSubspace_iff_posetSupport_subset {F Ω : Type*} [Field F] [Preorder Ω]
    {D : TauCeti.LinearCode F Ω} {J : Set Ω} (hJ : IsPosetIdeal J) :
    D ≤ coordSubspace F J ↔ posetSupport (D : Set (Ω → F)) ⊆ J := by
  rw [le_coordSubspace_iff_subcodeSupport_subset, posetSupport_def,
    hammingSupport_coe_eq_subcodeSupport, posetIdealClosure_le_iff hJ]

/-- Generalized poset weight $\mathbf{d}_r^{\mathbf{P}}(C)$ of $C \subseteq F^{\Omega}$. -/
noncomputable def gpwMap {F Ω : Type*} [Field F] [PartialOrder Ω]
    (C : TauCeti.LinearCode F Ω) (r : ℤ) : ℤ :=
  sInf {((posetSupport (D : Set (Ω → F))).ncard : ℤ) |
    (D : TauCeti.LinearCode F Ω) (_ : D ≤ C) (_ : (Module.finrank F D : ℤ) = r)}
theorem gpwMap_def {F Ω : Type*} [Field F] [PartialOrder Ω] (C : TauCeti.LinearCode F Ω) :
    gpwMap C = fun r ↦ sInf {((posetSupport (D : Set (Ω → F))).ncard : ℤ) |
      (D : TauCeti.LinearCode F Ω) (_ : D ≤ C) (_ : (Module.finrank F D : ℤ) = r)} := by rfl
theorem gpwMap_apply {F Ω : Type*} [Field F] [PartialOrder Ω]
    (C : TauCeti.LinearCode F Ω) (r : ℤ) :
    gpwMap C r = sInf {((posetSupport (D : Set (Ω → F))).ncard : ℤ) |
      (D : TauCeti.LinearCode F Ω) (_ : D ≤ C) (_ : (Module.finrank F D : ℤ) = r)} := by rfl

/-- The $l$-th poset profile $\mathbf{K}_l^{\mathbf{P}}(C)$ of $C \subseteq F^{\Omega}$. -/
noncomputable def posetProfileMap {F Ω : Type*} [Field F] [PartialOrder Ω]
    (C : TauCeti.LinearCode F Ω) (l : ℤ) : ℤ :=
  sSup {(Module.finrank F ↥(C ⊓ coordSubspace F J) : ℤ) |
    (J : Set Ω) (_ : IsPosetIdeal J) (_ : (J.ncard : ℤ) = l)}
theorem posetProfileMap_def {F Ω : Type*} [Field F] [PartialOrder Ω]
    (C : TauCeti.LinearCode F Ω) :
    posetProfileMap C = fun l ↦ sSup {(Module.finrank F ↥(C ⊓ coordSubspace F J) : ℤ) |
      (J : Set Ω) (_ : IsPosetIdeal J) (_ : (J.ncard : ℤ) = l)} := by rfl
theorem posetProfileMap_apply {F Ω : Type*} [Field F] [PartialOrder Ω]
    (C : TauCeti.LinearCode F Ω) (l : ℤ) :
    posetProfileMap C l = sSup {(Module.finrank F ↥(C ⊓ coordSubspace F J) : ℤ) |
      (J : Set Ω) (_ : IsPosetIdeal J) (_ : (J.ncard : ℤ) = l)} := by rfl

private lemma poset_galois_bundle {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) :
    (∀ r ∈ Set.Icc 0 (Module.finrank F C : ℤ), gpwMap C r =
      sInf {(J.ncard : ℤ) | (J : Set Ω) (_ : IsPosetIdeal J)
        (_ : r ≤ (Module.finrank F ↥(C ⊓ coordSubspace F J) : ℤ))}) ∧
    (∀ l ∈ Set.Icc 0 (Fintype.card Ω : ℤ), posetProfileMap C l =
      sSup {(Module.finrank F ↥(C ⊓ coordSubspace F J) : ℤ) | (J : Set Ω) (_ : IsPosetIdeal J)
        (_ : (J.ncard : ℤ) ≤ l)}) ∧
    IsIntGaloisConnection (Set.Icc 0 (Module.finrank F C : ℤ))
      (Set.Icc 0 (Fintype.card Ω : ℤ)) (gpwMap C) (posetProfileMap C) ∧
    posetProfileMap C 0 = 0 ∧
    (∀ l ∈ Set.Icc 1 (Fintype.card Ω : ℤ),
      posetProfileMap C l - posetProfileMap C (l - 1) ≤ 1) := by
  have huniv : (Set.univ : Set Ω).ncard = Fintype.card Ω :=
    (Set.ncard_univ Ω).trans Nat.card_eq_fintype_card
  exact coding_isIntGaloisConnection (K := F) (V := Ω → F) (α := Set Ω) (P := IsPosetIdeal)
    (sz := Set.ncard) (Δ := coordSubspace F) (cl := fun D ↦ posetSupport (D : Set (Ω → F))) C
    (fun _ ↦ isPosetIdeal_posetSupport _)
    (fun _ _ hJ ↦ le_coordSubspace_iff_posetSupport_subset hJ)
    (fun _ _ _ _ h ↦ Set.ncard_le_ncard h (Set.toFinite _))
    (fun _ _ _ _ h ↦ coordSubspace_mono F h)
    (fun J _ ↦ (Set.ncard_le_ncard (Set.subset_univ J) (Set.toFinite _)).trans_eq huniv)
    ⟨∅, isPosetIdeal_empty, Set.ncard_empty Ω, coordSubspace_empty F⟩
    ⟨Set.univ, isPosetIdeal_univ, huniv, coordSubspace_univ F⟩
    (fun _ hJ hlt ↦ exists_isPosetIdeal_superset_ncard_succ_of_lt hJ hlt)
    (fun _ hJ hpos ↦ let ⟨J', hJ', hs, hc⟩ := exists_isPosetIdeal_subset_ncard_pred_of_pos hJ hpos
      ⟨J', hJ', hs, hc.symm⟩)
    (fun J _ ↦ (finrank_coordSubspace F J).trans (one_mul J.ncard).symm) (gpwMap C)
    (posetProfileMap C) (gpwMap_apply C) (posetProfileMap_apply C)

theorem gpwMap_eq_sInf_posetIdeals {F Ω : Type*} [Field F] [PartialOrder Ω] [Finite Ω]
    (C : TauCeti.LinearCode F Ω) {r : ℤ} (hr : r ∈ Set.Icc 0 (Module.finrank F C : ℤ)) :
    gpwMap C r = sInf {(J.ncard : ℤ) | (J : Set Ω) (_ : IsPosetIdeal J)
      (_ : r ≤ (Module.finrank F ↥(C ⊓ coordSubspace F J) : ℤ))} := by
  let _ := Fintype.ofFinite Ω; exact (poset_galois_bundle C).1 r hr
theorem posetProfileMap_eq_sSup_le {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) {l : ℤ} (hl : l ∈ Set.Icc 0 (Fintype.card Ω : ℤ)) :
    posetProfileMap C l = sSup {(Module.finrank F ↥(C ⊓ coordSubspace F J) : ℤ) |
      (J : Set Ω) (_ : IsPosetIdeal J) (_ : (J.ncard : ℤ) ≤ l)} :=
  (poset_galois_bundle C).2.1 l hl
theorem isIntGaloisConnection_gpw_posetProfile {F Ω : Type*} [Field F] [PartialOrder Ω]
    [Fintype Ω] (C : TauCeti.LinearCode F Ω) :
    IsIntGaloisConnection (Set.Icc 0 (Module.finrank F C : ℤ)) (Set.Icc 0 (Fintype.card Ω : ℤ))
      (gpwMap C) (posetProfileMap C) := (poset_galois_bundle C).2.2.1
@[simp] theorem posetProfileMap_zero {F Ω : Type*} [Field F] [PartialOrder Ω] [Finite Ω]
    (C : TauCeti.LinearCode F Ω) : posetProfileMap C 0 = 0 := by
  let _ := Fintype.ofFinite Ω; exact (poset_galois_bundle C).2.2.2.1
theorem posetProfileMap_step_le {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) {l : ℤ} (hl : l ∈ Set.Icc 1 (Fintype.card Ω : ℤ)) :
    posetProfileMap C l - posetProfileMap C (l - 1) ≤ 1 := (poset_galois_bundle C).2.2.2.2 l hl

/-- When the poset $\Omega$ is an antichain, generalized poset weights coincide with generalized
Hamming weights. -/
theorem gpwMap_eq_ghwMap_of_isAntichain {F Ω : Type*} [Field F] [PartialOrder Ω]
    (hanti : ∀ x y : Ω, x ≤ y → x = y) (C : TauCeti.LinearCode F Ω) (r : ℤ) :
    gpwMap C r = ghwMap C r := by
  have hideal : ∀ B : Set Ω, IsPosetIdeal B := fun _ ↦
    isPosetIdeal_iff.mpr fun v u huv hv ↦ hanti u v huv ▸ hv
  have hsupp : ∀ D : TauCeti.LinearCode F Ω,
      posetSupport (D : Set (Ω → F)) = TauCeti.subcodeSupport D := fun D ↦ by
    rw [posetSupport_def, hammingSupport_coe_eq_subcodeSupport,
      posetIdealClosure_eq_self_of_isPosetIdeal (hideal _)]
  simp only [gpwMap_apply, ghwMap_apply, hsupp]

/-- When the poset $\Omega$ is an antichain, poset profiles coincide with dimension/length
profiles. -/
theorem posetProfileMap_eq_dlpMap_of_isAntichain {F Ω : Type*} [Field F] [PartialOrder Ω]
    (hanti : ∀ x y : Ω, x ≤ y → x = y) (C : TauCeti.LinearCode F Ω) (l : ℤ) :
    posetProfileMap C l = dlpMap C l := by
  have hideal : ∀ J : Set Ω, IsPosetIdeal J := fun _ ↦
    isPosetIdeal_iff.mpr fun v u huv hv ↦ hanti u v huv ▸ hv
  simp only [posetProfileMap_apply, dlpMap_apply, hideal, exists_true_left]

end PosetGalois

/-! ### Gabidulin rank-metric codes over arbitrary field extensions -/

section GabidulinGalois

/-- Scalar-extension linear map $F^{\iota} \to E^{\iota}$ applying `algebraMap F E` coordinatewise
for an algebra $E / F$. -/
def extVecLinearMap (F E ι : Type*) [CommSemiring F] [Semiring E] [Algebra F E] :
    (ι → F) →ₗ[F] (ι → E) where
  toFun w i := algebraMap F E (w i)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp [Algebra.smul_def]
theorem extVecLinearMap_def (F E ι : Type*) [CommSemiring F] [Semiring E] [Algebra F E] :
    (extVecLinearMap F E ι : (ι → F) → (ι → E)) = fun w i ↦ algebraMap F E (w i) := by rfl
@[simp, grind =] theorem extVecLinearMap_apply {F E ι : Type*} [CommSemiring F] [Semiring E]
    [Algebra F E] (w : ι → F) (i : ι) : extVecLinearMap F E ι w i = algebraMap F E (w i) := by rfl

/-- An $E$-subspace $V \subseteq E^{\iota}$ is $E/F$-closed if it admits an $E$-linearly
independent generating set lying in the $F$-rational locus $F^{\iota} \subseteq E^{\iota}$. -/
def IsExtClosedSubspace (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    (V : Submodule E (ι → E)) : Prop :=
  ∃ B : Set (ι → E), (∀ v ∈ B, ∀ i, v i ∈ Set.range (algebraMap F E)) ∧
    LinearIndependent E ((↑) : B → ι → E) ∧ Submodule.span E B = V
theorem isExtClosedSubspace_def (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    (V : Submodule E (ι → E)) : IsExtClosedSubspace F V =
      (∃ B : Set (ι → E), (∀ v ∈ B, ∀ i, v i ∈ Set.range (algebraMap F E)) ∧
        LinearIndependent E ((↑) : B → ι → E) ∧ Submodule.span E B = V) := by rfl
@[grind =] theorem isExtClosedSubspace_iff {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    {V : Submodule E (ι → E)} : IsExtClosedSubspace F V ↔
      ∃ B : Set (ι → E), (∀ v ∈ B, ∀ i, v i ∈ Set.range (algebraMap F E)) ∧
        LinearIndependent E ((↑) : B → ι → E) ∧ Submodule.span E B = V := Iff.rfl

private lemma linearIndependent_extVecLinearMap {F E ι κ : Type*} [Field F] [Field E]
    [Algebra F E] {f : κ → (ι → F)} (hf : LinearIndependent F f) :
    LinearIndependent E (fun k ↦ extVecLinearMap F E ι (f k)) := by
  rw [linearIndependent_iff'] at hf ⊢
  intro s c hc k₀ hk₀
  let b := Module.Basis.ofVectorSpace F E
  refine b.ext_elem fun j ↦ ?_
  change b.coord j (c k₀) = b.coord j 0; rw [map_zero]
  have hsum : ∑ k ∈ s, (b.coord j (c k)) • f k = 0 := by
    ext i
    have hci := congr_fun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, extVecLinearMap_apply, smul_eq_mul,
      Pi.zero_apply] at hci
    have hci' : ∑ k ∈ s, (f k i) • (c k) = 0 := by
      simpa only [Algebra.smul_def, mul_comm] using hci
    have hmap := congr_arg (b.coord j) hci'
    rw [map_sum, map_zero] at hmap
    change (∑ k ∈ s, (b.coord j (c k)) • f k) i = 0
    simpa only [Finset.sum_apply, Pi.smul_apply, map_smul, smul_eq_mul, mul_comm] using hmap
  exact hf s (fun k ↦ b.coord j (c k)) hsum k₀ hk₀
private lemma span_extVecLinearMap_coord_mem {F E ι ν : Type*} [Field F] [Field E] [Algebra F E]
    (b : Module.Basis ν F E) (W : Submodule F (ι → F)) {v : ι → E}
    (hv : v ∈ Submodule.span E (extVecLinearMap F E ι '' (W : Set (ι → F)))) (j : ν) :
    (fun i ↦ b.repr (v i) j) ∈ W := by
  rcases Submodule.mem_span_set'.mp hv with ⟨n, c, g, rfl⟩
  choose w hw hgw using fun k ↦ (g k).2
  have heq : (fun i ↦ b.repr ((∑ k : Fin n, c k • (g k : ι → E)) i) j) =
      ∑ k : Fin n, (b.repr (c k) j) • w k := by
    ext i; simp only [← b.coord_apply j, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ k : Fin n, c k * (g k : ι → E) i = ∑ k : Fin n, (w k i) • c k :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [← hgw k, extVecLinearMap_apply, Algebra.smul_def, mul_comm]
    rw [hsum, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  exact heq ▸ W.sum_mem fun k _ ↦ W.smul_mem _ (hw k)
private lemma extVecLinearMap_mem_span_iff {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    (W : Submodule F (ι → F)) (w : ι → F) :
    extVecLinearMap F E ι w ∈ Submodule.span E (extVecLinearMap F E ι '' (W : Set (ι → F))) ↔
      w ∈ W := by
  refine ⟨fun hv ↦ ?_, fun hw ↦ Submodule.subset_span ⟨w, hw, rfl⟩⟩
  let b := Module.Basis.ofVectorSpace F E
  have h1ne : b.repr 1 ≠ 0 := fun h0 ↦ one_ne_zero (b.repr.injective (h0.trans (map_zero _).symm))
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp h1ne
  rw [Finsupp.zero_apply] at hj
  have hmem := span_extVecLinearMap_coord_mem b W hv j
  have heq : (fun i ↦ b.repr (extVecLinearMap F E ι w i) j) = (b.repr 1 j) • w := by
    ext i; rw [← b.coord_apply j, ← b.coord_apply j]
    have hsmul : extVecLinearMap F E ι w i = (w i) • (1 : E) := by simp [Algebra.smul_def]
    rw [hsmul, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [heq] at hmem
  have hinv := W.smul_mem (b.repr 1 j)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hj, one_smul] at hinv
private lemma isExtClosed_and_finrank_span {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    (W : Submodule F (ι → F)) :
    IsExtClosedSubspace F (Submodule.span E (extVecLinearMap F E ι '' (W : Set (ι → F)))) ∧
      Module.finrank E (Submodule.span E (extVecLinearMap F E ι '' (W : Set (ι → F)))) =
        Module.finrank F W := by
  let bW := Module.Basis.ofVectorSpace F W
  let f : Module.Basis.ofVectorSpaceIndex F W → (ι → E) :=
    fun k ↦ extVecLinearMap F E ι (bW k : ι → F)
  have hf_li : LinearIndependent E f :=
    linearIndependent_extVecLinearMap (bW.linearIndependent.map' W.subtype W.ker_subtype)
  have hspan_eq : Submodule.span E (Set.range f) =
      Submodule.span E (extVecLinearMap F E ι '' (W : Set (ι → F))) := by
    refine le_antisymm (Submodule.span_mono fun _ ⟨k, hk⟩ ↦ hk ▸ ⟨_, (bW k).2, rfl⟩)
      (Submodule.span_le.mpr ?_)
    rintro _ ⟨w, hw, rfl⟩
    have hw_span : (⟨w, hw⟩ : W) ∈ Submodule.span F (Set.range bW) := by rw [bW.span_eq]; trivial
    rcases Submodule.mem_span_set'.mp hw_span with ⟨n, c, g, hg⟩
    have hw_eq : w = ∑ t : Fin n, c t • ((g t : W) : ι → F) := by
      simpa using (congr_arg Subtype.val hg).symm
    have hext_eq : extVecLinearMap F E ι w =
        ∑ t : Fin n, algebraMap F E (c t) • extVecLinearMap F E ι ((g t : W) : ι → F) := by
      rw [hw_eq, map_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_; ext i; simp [Algebra.smul_def]
    rw [hext_eq]
    refine Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rcases (g t).2 with ⟨k, hk⟩; exact ⟨k, by dsimp [f]; rw [hk]⟩
  have hli_sub : LinearIndependent E ((↑) : Set.range f → ι → E) := by
    have hcomp : ((↑) : Set.range f → ι → E) =
        f ∘ (Equiv.ofInjective f hf_li.injective).symm := by ext ⟨_, k, rfl⟩ i; simp
    exact hcomp ▸ hf_li.comp _ (Equiv.injective _)
  refine ⟨⟨Set.range f, by rintro _ ⟨k, rfl⟩ i; exact ⟨(bW k : ι → F) i, rfl⟩,
    hli_sub, hspan_eq⟩, ?_⟩
  rw [← hspan_eq, Module.finrank_eq_nat_card_basis (Module.Basis.span hf_li),
    Module.finrank_eq_nat_card_basis bW]
private lemma span_comap_eq_of_isExtClosed {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    {V : Submodule E (ι → E)} (hV : IsExtClosedSubspace F V) :
    Submodule.span E (extVecLinearMap F E ι ''
      (((V.restrictScalars F).comap (extVecLinearMap F E ι) : Submodule F (ι → F)) :
        Set (ι → F))) = V := by
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨_, hw, h⟩ ↦ h ▸ hw) ?_
  rcases hV with ⟨B, hBr, -, rfl⟩
  refine Submodule.span_le.mpr fun v hvB ↦ ?_
  choose w hw using hBr v hvB
  have hw_eq : extVecLinearMap F E ι w = v := funext hw
  have hw_mem : w ∈ ((Submodule.span E B).restrictScalars F).comap (extVecLinearMap F E ι) := by
    change extVecLinearMap F E ι w ∈ Submodule.span E B; exact hw_eq ▸ Submodule.subset_span hvB
  exact hw_eq ▸ Submodule.subset_span ⟨w, hw_mem, rfl⟩

/-- Order isomorphism between $F$-subspaces $W \subseteq F^{\iota}$ and $E/F$-closed $E$-subspaces
$V \subseteq E^{\iota}$ over an arbitrary field extension $E / F$. -/
noncomputable def extClosedOrderIso (F : Type*) {E : Type*} (ι : Type*) [Field F] [Field E]
    [Algebra F E] :
    Submodule F (ι → F) ≃o {V : Submodule E (ι → E) // IsExtClosedSubspace F V} where
  toFun W := ⟨Submodule.span E (extVecLinearMap F E ι '' (W : Set (ι → F))),
    (isExtClosed_and_finrank_span W).1⟩
  invFun V := (V.1.restrictScalars F).comap (extVecLinearMap F E ι)
  left_inv W := by ext w; exact extVecLinearMap_mem_span_iff W w
  right_inv V := by ext v; exact SetLike.ext_iff.mp (span_comap_eq_of_isExtClosed V.2) v
  map_rel_iff' {W₁ W₂} := ⟨fun h w hw ↦ (extVecLinearMap_mem_span_iff W₂ w).mp
    (h ((extVecLinearMap_mem_span_iff W₁ w).mpr hw)),
    fun h ↦ Submodule.span_mono (Set.image_mono h)⟩
theorem coe_extClosedOrderIso (F : Type*) {E : Type*} (ι : Type*) [Field F] [Field E]
    [Algebra F E] (W : Submodule F (ι → F)) : (extClosedOrderIso (E := E) F ι W).1 =
      Submodule.span E (extVecLinearMap F E ι '' (W : Set (ι → F))) := by rfl
theorem isExtClosedSubspace_iff_exists_submodule {F E ι : Type*} [Field F] [Field E]
    [Algebra F E] {V : Submodule E (ι → E)} : IsExtClosedSubspace F V ↔
      ∃ W : Submodule F (ι → F), V = Submodule.span E (extVecLinearMap F E ι '' (W : Set _)) :=
  ⟨fun hV ↦ ⟨(extClosedOrderIso F ι).symm ⟨V, hV⟩, (span_comap_eq_of_isExtClosed hV).symm⟩,
    by rintro ⟨W, rfl⟩; exact (isExtClosed_and_finrank_span W).1⟩
theorem finrank_extClosedOrderIso (F : Type*) {E : Type*} (ι : Type*) [Field F] [Field E]
    [Algebra F E] (W : Submodule F (ι → F)) :
    Module.finrank E (extClosedOrderIso (E := E) F ι W).1 = Module.finrank F W :=
  (isExtClosed_and_finrank_span W).2

/-- Coordinatewise characterization of `(extClosedOrderIso F ι W).1` with respect to any $F$-basis
of $E$ when $\iota$ is finite. -/
theorem mem_extClosedOrderIso_iff {F E ι ν : Type*} [Field F] [Field E] [Algebra F E] [Finite ι]
    (b : Module.Basis ν F E) (W : Submodule F (ι → F)) (v : ι → E) :
    v ∈ (extClosedOrderIso (E := E) F ι W).1 ↔ ∀ j : ν, (fun i ↦ b.repr (v i) j) ∈ W := by
  classical
  let _ := Fintype.ofFinite ι
  refine ⟨fun hv j ↦ span_extVecLinearMap_coord_mem b W hv j, fun hv ↦ ?_⟩
  let S : Finset ν := Finset.univ.biUnion fun i : ι ↦ (b.repr (v i)).support
  have hv_eq : v = ∑ j ∈ S, (b j) • extVecLinearMap F E ι (fun i ↦ b.repr (v i) j) := by
    ext i; simp only [Finset.sum_apply, Pi.smul_apply, extVecLinearMap_apply, smul_eq_mul]
    have hsub : (b.repr (v i)).support ⊆ S :=
      Finset.subset_biUnion_of_mem (fun i' : ι ↦ (b.repr (v i')).support) (Finset.mem_univ i)
    have hsum : ∑ j ∈ S, b j * algebraMap F E (b.repr (v i) j) =
        ∑ j ∈ S, (b.repr (v i) j) • b j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.smul_def, mul_comm]
    rw [hsum, ← Finsupp.linearCombination_apply_of_mem_supported F hsub, b.linearCombination_repr]
  rw [hv_eq, coe_extClosedOrderIso]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hv j, rfl⟩)

@[simp] theorem extClosedOrderIso_bot (F : Type*) {E : Type*} (ι : Type*) [Field F] [Field E]
    [Algebra F E] : (extClosedOrderIso (E := E) F ι ⊥).1 = ⊥ := by
  rw [coe_extClosedOrderIso]; simp
@[simp] theorem extClosedOrderIso_top (F : Type*) {E : Type*} (ι : Type*) [Field F] [Field E]
    [Algebra F E] [Finite ι] : (extClosedOrderIso (E := E) F ι ⊤).1 = ⊤ := by
  ext v; rw [mem_extClosedOrderIso_iff (Module.Basis.ofVectorSpace F E)]; simp
@[simp] theorem isExtClosedSubspace_bot (F : Type*) {E ι : Type*} [Field F] [Field E]
    [Algebra F E] : IsExtClosedSubspace F (⊥ : Submodule E (ι → E)) := by
  rw [← extClosedOrderIso_bot F ι]; exact (extClosedOrderIso F ι ⊥).2
@[simp] theorem isExtClosedSubspace_top (F : Type*) {E ι : Type*} [Field F] [Field E]
    [Algebra F E] [Finite ι] : IsExtClosedSubspace F (⊤ : Submodule E (ι → E)) := by
  rw [← extClosedOrderIso_top F ι]; exact (extClosedOrderIso F ι ⊤).2

/-- Scalar extension of $F$-subspaces commutes with `Submodule.euclideanDual` on finite index
sets. -/
theorem euclideanDual_extClosedOrderIso (F : Type*) {E : Type*} (ι : Type*) [Field F] [Field E]
    [Algebra F E] [Fintype ι] (W : Submodule F (ι → F)) :
    Submodule.euclideanDual (extClosedOrderIso (E := E) F ι W).1 =
      (extClosedOrderIso F ι (Submodule.euclideanDual W)).1 := by
  let b := Module.Basis.ofVectorSpace F E
  ext v
  have hcoord : ∀ j (w : ι → F),
      b.coord j (extVecLinearMap F E ι w ⬝ᵥ v) = w ⬝ᵥ fun i ↦ b.repr (v i) j := fun j w ↦ by
    have hdot : extVecLinearMap F E ι w ⬝ᵥ v = ∑ i : ι, (w i) • (v i) := by
      simp [dotProduct, Algebra.smul_def]
    rw [hdot, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, b.coord_apply, smul_eq_mul]
  rw [coe_extClosedOrderIso, Submodule.mem_euclideanDual_span, mem_extClosedOrderIso_iff b]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Submodule.mem_euclideanDual]
  refine ⟨fun hv j w hw ↦ ?_, fun hv w hw ↦ b.ext_elem fun j ↦ ?_⟩
  · rw [← hcoord j w, hv w hw, map_zero]
  · rw [map_zero, Finsupp.zero_apply, ← b.coord_apply, hcoord j w, hv j w hw]
theorem isExtClosedSubspace_euclideanDual {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] {V : Submodule E (ι → E)} (hV : IsExtClosedSubspace F V) :
    IsExtClosedSubspace F (Submodule.euclideanDual V) := by
  have heq : V = (extClosedOrderIso F ι ((extClosedOrderIso F ι).symm ⟨V, hV⟩)).1 := by simp
  rw [heq, euclideanDual_extClosedOrderIso]; exact (extClosedOrderIso F ι _).2

/-- The $E/F$-closure $D^{\ast}$ of $D \subseteq E^{\iota}$, defined as the intersection of all
$E/F$-closed subspaces containing $D$. -/
def gabidulinClosure (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    (D : Set (ι → E)) : Submodule E (ι → E) :=
  sInf {V : Submodule E (ι → E) | IsExtClosedSubspace F V ∧ D ⊆ V}
theorem gabidulinClosure_def (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    (D : Set (ι → E)) : gabidulinClosure F D =
      sInf {V : Submodule E (ι → E) | IsExtClosedSubspace F V ∧ D ⊆ V} := by rfl
private lemma gabidulinClosure_eq_extClosedOrderIso {F E ι : Type*} [Field F] [Field E]
    [Algebra F E] [Finite ι] (D : Set (ι → E)) :
    let b := Module.Basis.ofVectorSpace F E
    gabidulinClosure F D = (extClosedOrderIso (E := E) F ι
      (Submodule.span F {u : ι → F | ∃ v ∈ D, ∃ j, u = fun i ↦ b.repr (v i) j})).1 := by
  intro b
  let W₀ : Submodule F (ι → F) :=
    Submodule.span F {u : ι → F | ∃ v ∈ D, ∃ j, u = fun i ↦ b.repr (v i) j}
  have hDV₀ : D ⊆ (extClosedOrderIso (E := E) F ι W₀).1 := fun v hvD ↦
    (mem_extClosedOrderIso_iff b W₀ v).mpr fun j ↦ Submodule.subset_span ⟨v, hvD, j, rfl⟩
  rw [gabidulinClosure_def]
  refine le_antisymm (sInf_le ⟨(extClosedOrderIso F ι W₀).2, hDV₀⟩) (le_sInf fun V ⟨hV, hDV⟩ ↦ ?_)
  let W := (extClosedOrderIso F ι).symm ⟨V, hV⟩
  have hVW : V = (extClosedOrderIso F ι W).1 := by simp [W]
  have hW₀W : W₀ ≤ W := Submodule.span_le.mpr fun _ ⟨v, hvD, j, hu⟩ ↦
    hu ▸ (mem_extClosedOrderIso_iff b W v).mp (hVW ▸ hDV hvD) j
  exact hVW ▸ (extClosedOrderIso F ι).monotone hW₀W
theorem isExtClosedSubspace_gabidulinClosure (F : Type*) {E ι : Type*} [Field F] [Field E]
    [Algebra F E] [Finite ι] (D : Set (ι → E)) :
    IsExtClosedSubspace F (gabidulinClosure F D) := by
  rw [gabidulinClosure_eq_extClosedOrderIso]; exact (extClosedOrderIso F ι _).2
theorem subset_gabidulinClosure (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    (D : Set (ι → E)) : D ⊆ gabidulinClosure F D := fun _ hv ↦ by
  change _ ∈ gabidulinClosure F D; rw [gabidulinClosure_def, Submodule.mem_sInf]
  exact fun _ ⟨_, hDV⟩ ↦ hDV hv
theorem gabidulinClosure_le_iff {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    {D : Set (ι → E)} {V : Submodule E (ι → E)} (hV : IsExtClosedSubspace F V) :
    gabidulinClosure F D ≤ V ↔ D ⊆ V :=
  ⟨fun h ↦ (subset_gabidulinClosure F D).trans h, fun hDV ↦ sInf_le ⟨hV, hDV⟩⟩

/-- Generalized rank weight $\mathbf{d}_r^G(C)$ of $C \subseteq E^{\iota}$ relative to $E / F$. -/
noncomputable def gabidulinGRW (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    (C : Submodule E (ι → E)) (r : ℤ) : ℤ :=
  sInf {(Module.finrank E (gabidulinClosure F (D : Set (ι → E))) : ℤ) |
    (D : Submodule E (ι → E)) (_ : D ≤ C) (_ : (Module.finrank E D : ℤ) = r)}
theorem gabidulinGRW_def (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    (C : Submodule E (ι → E)) : gabidulinGRW F C = fun r ↦
      sInf {(Module.finrank E (gabidulinClosure F (D : Set (ι → E))) : ℤ) |
        (D : Submodule E (ι → E)) (_ : D ≤ C) (_ : (Module.finrank E D : ℤ) = r)} := by rfl
theorem gabidulinGRW_apply (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    (C : Submodule E (ι → E)) (r : ℤ) : gabidulinGRW F C r =
      sInf {(Module.finrank E (gabidulinClosure F (D : Set (ι → E))) : ℤ) |
        (D : Submodule E (ι → E)) (_ : D ≤ C) (_ : (Module.finrank E D : ℤ) = r)} := by rfl

/-- Dimension/intersection profile $\mathbf{K}_l^G(C)$ of $C \subseteq E^{\iota}$ over $E / F$. -/
noncomputable def gabidulinDIP (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    (C : Submodule E (ι → E)) (l : ℤ) : ℤ :=
  sSup {(Module.finrank E ↥(C ⊓ V) : ℤ) |
    (V : Submodule E (ι → E)) (_ : IsExtClosedSubspace F V) (_ : (Module.finrank E V : ℤ) = l)}
theorem gabidulinDIP_def (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    (C : Submodule E (ι → E)) : gabidulinDIP F C = fun l ↦ sSup {(Module.finrank E ↥(C ⊓ V) : ℤ) |
      (V : Submodule E (ι → E)) (_ : IsExtClosedSubspace F V)
      (_ : (Module.finrank E V : ℤ) = l)} := by rfl
theorem gabidulinDIP_apply (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    (C : Submodule E (ι → E)) (l : ℤ) :
    gabidulinDIP F C l = sSup {(Module.finrank E ↥(C ⊓ V) : ℤ) |
      (V : Submodule E (ι → E)) (_ : IsExtClosedSubspace F V)
      (_ : (Module.finrank E V : ℤ) = l)} := by rfl

private lemma exists_extClosed_superset_finrank_succ {F E ι : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ι] {V : Submodule E (ι → E)} (hV : IsExtClosedSubspace F V)
    (hlt : Module.finrank E V < Fintype.card ι) :
    ∃ V' : Submodule E (ι → E), IsExtClosedSubspace F V' ∧ V ≤ V' ∧
      Module.finrank E V' = Module.finrank E V + 1 := by
  let W := (extClosedOrderIso F ι).symm ⟨V, hV⟩
  have hVW : V = (extClosedOrderIso F ι W).1 := by simp [W]
  have hdimW : Module.finrank F W = Module.finrank E V := by rw [hVW, finrank_extClosedOrderIso]
  obtain ⟨W', hWW', hdimW'⟩ := exists_ge_and_finrank_succ W
    (by rwa [Module.finrank_fintype_fun_eq_card, hdimW])
  exact ⟨(extClosedOrderIso F ι W').1, (extClosedOrderIso F ι W').2,
    hVW ▸ (extClosedOrderIso F ι).monotone hWW',
    by rw [finrank_extClosedOrderIso, hdimW', hdimW]⟩
private lemma exists_extClosed_subset_finrank_pred {F E ι : Type*} [Field F] [Field E]
    [Algebra F E] {V : Submodule E (ι → E)} (hV : IsExtClosedSubspace F V)
    (hpos : 0 < Module.finrank E V) :
    ∃ V' : Submodule E (ι → E), IsExtClosedSubspace F V' ∧ V' ≤ V ∧
      Module.finrank E V = Module.finrank E V' + 1 := by
  let W := (extClosedOrderIso F ι).symm ⟨V, hV⟩
  have hVW : V = (extClosedOrderIso F ι W).1 := by simp [W]
  have hdimW : Module.finrank F W = Module.finrank E V := by rw [hVW, finrank_extClosedOrderIso]
  obtain ⟨W', hW'W, hdimW'⟩ :=
    exists_le_and_finrank_eq W (r := Module.finrank E V - 1) (by omega)
  exact ⟨(extClosedOrderIso F ι W').1, (extClosedOrderIso F ι W').2,
    hVW ▸ (extClosedOrderIso F ι).monotone hW'W,
    by rw [finrank_extClosedOrderIso, hdimW']; omega⟩

private lemma gabidulin_galois_bundle (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] (C : Submodule E (ι → E)) :
    (∀ r ∈ Set.Icc 0 (Module.finrank E C : ℤ), gabidulinGRW F C r =
      sInf {(Module.finrank E V : ℤ) | (V : Submodule E (ι → E)) (_ : IsExtClosedSubspace F V)
        (_ : r ≤ (Module.finrank E ↥(C ⊓ V) : ℤ))}) ∧
    (∀ l ∈ Set.Icc 0 (Fintype.card ι : ℤ), gabidulinDIP F C l =
      sSup {(Module.finrank E ↥(C ⊓ V) : ℤ) | (V : Submodule E (ι → E))
        (_ : IsExtClosedSubspace F V) (_ : (Module.finrank E V : ℤ) ≤ l)}) ∧
    IsIntGaloisConnection (Set.Icc 0 (Module.finrank E C : ℤ)) (Set.Icc 0 (Fintype.card ι : ℤ))
      (gabidulinGRW F C) (gabidulinDIP F C) ∧
    gabidulinDIP F C 0 = 0 ∧
    (∀ l ∈ Set.Icc 1 (Fintype.card ι : ℤ), gabidulinDIP F C l - gabidulinDIP F C (l - 1) ≤ 1) :=
  coding_isIntGaloisConnection (K := E) (V := ι → E) (α := Submodule E (ι → E))
    (P := IsExtClosedSubspace F) (sz := fun V : Submodule E (ι → E) ↦ Module.finrank E V)
    (Δ := fun V ↦ V) (cl := fun D ↦ gabidulinClosure F (D : Set (ι → E))) C
    (fun _ ↦ isExtClosedSubspace_gabidulinClosure F _)
    (fun D _ hV ↦ (gabidulinClosure_le_iff (D := (D : Set (ι → E))) hV).symm)
    (fun _ _ _ _ h ↦ Submodule.finrank_mono h) (fun _ _ _ _ h ↦ h)
    (fun V _ ↦ (Submodule.finrank_le V).trans_eq (Module.finrank_fintype_fun_eq_card E))
    ⟨⊥, isExtClosedSubspace_bot F, finrank_bot E (ι → E), rfl⟩
    ⟨⊤, isExtClosedSubspace_top F,
      (finrank_top E (ι → E)).trans (Module.finrank_fintype_fun_eq_card E), rfl⟩
    (fun _ hV hlt ↦ exists_extClosed_superset_finrank_succ hV hlt)
    (fun _ hV hpos ↦ exists_extClosed_subset_finrank_pred hV hpos)
    (fun V _ ↦ (one_mul (Module.finrank E V)).symm) (gabidulinGRW F C) (gabidulinDIP F C)
    (gabidulinGRW_apply F C) (gabidulinDIP_apply F C)

theorem gabidulinGRW_eq_sInf_extClosed (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Finite ι] (C : Submodule E (ι → E)) {r : ℤ} (hr : r ∈ Set.Icc 0 (Module.finrank E C : ℤ)) :
    gabidulinGRW F C r = sInf {(Module.finrank E V : ℤ) |
      (V : Submodule E (ι → E)) (_ : IsExtClosedSubspace F V)
      (_ : r ≤ (Module.finrank E ↥(C ⊓ V) : ℤ))} := by
  let _ := Fintype.ofFinite ι; exact (gabidulin_galois_bundle F C).1 r hr
theorem gabidulinDIP_eq_sSup_le (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] (C : Submodule E (ι → E)) {l : ℤ} (hl : l ∈ Set.Icc 0 (Fintype.card ι : ℤ)) :
    gabidulinDIP F C l = sSup {(Module.finrank E ↥(C ⊓ V) : ℤ) |
      (V : Submodule E (ι → E)) (_ : IsExtClosedSubspace F V)
      (_ : (Module.finrank E V : ℤ) ≤ l)} := (gabidulin_galois_bundle F C).2.1 l hl
theorem isIntGaloisConnection_gabidulin (F : Type*) {E ι : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ι] (C : Submodule E (ι → E)) :
    IsIntGaloisConnection (Set.Icc 0 (Module.finrank E C : ℤ)) (Set.Icc 0 (Fintype.card ι : ℤ))
      (gabidulinGRW F C) (gabidulinDIP F C) := (gabidulin_galois_bundle F C).2.2.1
@[simp] theorem gabidulinDIP_zero (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Finite ι] (C : Submodule E (ι → E)) : gabidulinDIP F C 0 = 0 := by
  let _ := Fintype.ofFinite ι; exact (gabidulin_galois_bundle F C).2.2.2.1
theorem gabidulinDIP_step_le (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] (C : Submodule E (ι → E)) {l : ℤ} (hl : l ∈ Set.Icc 1 (Fintype.card ι : ℤ)) :
    gabidulinDIP F C l - gabidulinDIP F C (l - 1) ≤ 1 :=
  (gabidulin_galois_bundle F C).2.2.2.2 l hl

end GabidulinGalois

/-! ### Delsarte matrix codes -/

section DelsarteGalois

/-- Column space $\mathrm{col}(\alpha) \subseteq F^{\mu}$ of a matrix
$\alpha \in \mathrm{Mat}_{\mu, \nu}(F)$. -/
def matrixColSpace {F μ ν : Type*} [Semiring F] (α : Matrix μ ν F) : Submodule F (μ → F) :=
  Submodule.span F (Set.range α.transpose)
theorem matrixColSpace_def {F μ ν : Type*} [Semiring F] (α : Matrix μ ν F) :
    matrixColSpace α = Submodule.span F (Set.range α.transpose) := by rfl
@[simp, grind =] theorem matrixColSpace_le_iff {F μ ν : Type*} [Semiring F]
    {α : Matrix μ ν F} {U : Submodule F (μ → F)} :
    matrixColSpace α ≤ U ↔ ∀ j : ν, (fun i ↦ α i j) ∈ U := by
  rw [matrixColSpace_def, Submodule.span_le]
  exact ⟨fun h j ↦ h ⟨j, rfl⟩, by rintro h _ ⟨j, rfl⟩; exact h j⟩
theorem col_mem_matrixColSpace {F μ ν : Type*} [Semiring F] (α : Matrix μ ν F) (j : ν) :
    (fun i ↦ α i j) ∈ matrixColSpace α := (matrixColSpace_le_iff.mp le_rfl) j

/-- Column support $\mathrm{CSupp}(D) = \sum_{\alpha \in D} \mathrm{col}(\alpha)$ of
$D \subseteq \mathrm{Mat}_{\mu, \nu}(F)$. -/
def matrixColSupport {F μ ν : Type*} [Semiring F]
    (D : Set (Matrix μ ν F)) : Submodule F (μ → F) := ⨆ α ∈ D, matrixColSpace α
theorem matrixColSupport_def {F μ ν : Type*} [Semiring F] (D : Set (Matrix μ ν F)) :
    matrixColSupport D = ⨆ α ∈ D, matrixColSpace α := by rfl
@[simp, grind =] theorem matrixColSupport_le_iff {F μ ν : Type*} [Semiring F]
    {D : Set (Matrix μ ν F)} {U : Submodule F (μ → F)} :
    matrixColSupport D ≤ U ↔ ∀ α ∈ D, matrixColSpace α ≤ U := iSup₂_le_iff

/-- Matrix submodule $\delta(U) = \{\alpha \in \mathrm{Mat}_{\mu, \nu}(F) \mid
\mathrm{col}(\alpha) \subseteq U\}$. -/
def matrixDelta {F μ ν : Type*} [Semiring F] (U : Submodule F (μ → F)) :
    Submodule F (Matrix μ ν F) where
  carrier := {α : Matrix μ ν F | matrixColSpace α ≤ U}
  add_mem' hα hβ := matrixColSpace_le_iff.mpr fun j ↦
    U.add_mem (matrixColSpace_le_iff.mp hα j) (matrixColSpace_le_iff.mp hβ j)
  zero_mem' := matrixColSpace_le_iff.mpr fun _ ↦ U.zero_mem
  smul_mem' c _ hα := matrixColSpace_le_iff.mpr fun j ↦
    U.smul_mem c (matrixColSpace_le_iff.mp hα j)
theorem matrixDelta_def {F μ ν : Type*} [Semiring F] (U : Submodule F (μ → F)) :
    (matrixDelta (ν := ν) U : Set (Matrix μ ν F)) =
      {α : Matrix μ ν F | matrixColSpace α ≤ U} := by rfl
@[simp, grind =] theorem mem_matrixDelta {F μ ν : Type*} [Semiring F] {U : Submodule F (μ → F)}
    {α : Matrix μ ν F} : α ∈ matrixDelta U ↔ matrixColSpace α ≤ U := Iff.rfl
@[simp] theorem matrixDelta_bot {F μ ν : Type*} [Semiring F] :
    matrixDelta (ν := ν) (⊥ : Submodule F (μ → F)) = ⊥ := by
  ext α; simp only [mem_matrixDelta, matrixColSpace_le_iff, Submodule.mem_bot]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ congr_fun (h j) i, fun h j ↦ by rw [h]; rfl⟩
@[simp] theorem matrixDelta_top {F μ ν : Type*} [Semiring F] :
    matrixDelta (ν := ν) (⊤ : Submodule F (μ → F)) = ⊤ := by ext α; simp
theorem matrixDelta_mono {F μ ν : Type*} [Semiring F] {U₁ U₂ : Submodule F (μ → F)}
    (h : U₁ ≤ U₂) : matrixDelta (ν := ν) U₁ ≤ matrixDelta (ν := ν) U₂ := fun _ hα ↦ hα.trans h
theorem le_matrixDelta_iff_matrixColSupport_le {F μ ν : Type*} [Semiring F]
    {D : Submodule F (Matrix μ ν F)} {U : Submodule F (μ → F)} :
    D ≤ matrixDelta U ↔ matrixColSupport (D : Set (Matrix μ ν F)) ≤ U :=
  matrixColSupport_le_iff.symm

/-- Dimension formula $\dim_F(\delta(U)) = |\nu| \cdot \dim_F(U)$ for $U \subseteq F^{\mu}$. -/
theorem finrank_matrixDelta {F μ ν : Type*} [Field F] [Finite μ] [Fintype ν]
    (U : Submodule F (μ → F)) :
    Module.finrank F (matrixDelta (ν := ν) U) = Fintype.card ν * Module.finrank F U := by
  let _ := Fintype.ofFinite μ
  let e : (ν → U) ≃ₗ[F] matrixDelta (ν := ν) U :=
    { toFun := fun f ↦ ⟨fun i j ↦ (f j).1 i, matrixColSpace_le_iff.mpr fun j ↦ (f j).2⟩
      invFun := fun α j ↦ ⟨fun i ↦ α.1 i j, matrixColSpace_le_iff.mp α.2 j⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [← e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Generalized matrix weight $\mathbf{d}_r^M(C)$ of $C \subseteq \mathrm{Mat}_{\mu, \nu}(F)$. -/
noncomputable def delsarteGMW {F μ ν : Type*} [Field F]
    (C : Submodule F (Matrix μ ν F)) (r : ℤ) : ℤ :=
  sInf {(Module.finrank F (matrixColSupport (D : Set (Matrix μ ν F))) : ℤ) |
    (D : Submodule F (Matrix μ ν F)) (_ : D ≤ C) (_ : (Module.finrank F D : ℤ) = r)}
theorem delsarteGMW_def {F μ ν : Type*} [Field F] (C : Submodule F (Matrix μ ν F)) :
    delsarteGMW C = fun r ↦
      sInf {(Module.finrank F (matrixColSupport (D : Set (Matrix μ ν F))) : ℤ) |
        (D : Submodule F (Matrix μ ν F)) (_ : D ≤ C) (_ : (Module.finrank F D : ℤ) = r)} := by rfl
theorem delsarteGMW_apply {F μ ν : Type*} [Field F] (C : Submodule F (Matrix μ ν F)) (r : ℤ) :
    delsarteGMW C r = sInf {(Module.finrank F (matrixColSupport (D : Set (Matrix μ ν F))) : ℤ) |
      (D : Submodule F (Matrix μ ν F)) (_ : D ≤ C) (_ : (Module.finrank F D : ℤ) = r)} := by rfl

/-- Dimension/rank-support profile $\mathbf{K}_l^M(C)$ of a matrix code
$C \subseteq \mathrm{Mat}_{\mu, \nu}(F)$. -/
noncomputable def delsarteDRP {F μ ν : Type*} [Field F]
    (C : Submodule F (Matrix μ ν F)) (l : ℤ) : ℤ :=
  sSup {(Module.finrank F ↥(C ⊓ matrixDelta U) : ℤ) |
    (U : Submodule F (μ → F)) (_ : (Module.finrank F U : ℤ) = l)}
theorem delsarteDRP_def {F μ ν : Type*} [Field F] (C : Submodule F (Matrix μ ν F)) :
    delsarteDRP C = fun l ↦ sSup {(Module.finrank F ↥(C ⊓ matrixDelta U) : ℤ) |
      (U : Submodule F (μ → F)) (_ : (Module.finrank F U : ℤ) = l)} := by rfl
theorem delsarteDRP_apply {F μ ν : Type*} [Field F] (C : Submodule F (Matrix μ ν F)) (l : ℤ) :
    delsarteDRP C l = sSup {(Module.finrank F ↥(C ⊓ matrixDelta U) : ℤ) |
      (U : Submodule F (μ → F)) (_ : (Module.finrank F U : ℤ) = l)} := by rfl

private lemma delsarte_galois_bundle {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) :
    (∀ r ∈ Set.Icc 0 (Module.finrank F C : ℤ), delsarteGMW C r =
      sInf {(Module.finrank F U : ℤ) | (U : Submodule F (μ → F)) (_ : True)
        (_ : r ≤ (Module.finrank F ↥(C ⊓ matrixDelta (ν := ν) U) : ℤ))}) ∧
    (∀ l ∈ Set.Icc 0 (Fintype.card μ : ℤ), delsarteDRP C l =
      sSup {(Module.finrank F ↥(C ⊓ matrixDelta (ν := ν) U) : ℤ) |
        (U : Submodule F (μ → F)) (_ : True) (_ : (Module.finrank F U : ℤ) ≤ l)}) ∧
    IsIntGaloisConnection (Set.Icc 0 (Module.finrank F C : ℤ)) (Set.Icc 0 (Fintype.card μ : ℤ))
      (delsarteGMW C) (delsarteDRP C) ∧
    delsarteDRP C 0 = 0 ∧
    (∀ l ∈ Set.Icc 1 (Fintype.card μ : ℤ),
      delsarteDRP C l - delsarteDRP C (l - 1) ≤ (Fintype.card ν : ℤ)) :=
  coding_isIntGaloisConnection (K := F) (V := Matrix μ ν F) (α := Submodule F (μ → F))
    (P := fun _ ↦ True) (sz := fun U : Submodule F (μ → F) ↦ Module.finrank F U)
    (Δ := matrixDelta (ν := ν)) (cl := fun D ↦ matrixColSupport (D : Set (Matrix μ ν F))) C
    (fun _ ↦ trivial) (fun _ _ _ ↦ le_matrixDelta_iff_matrixColSupport_le)
    (fun _ _ _ _ h ↦ Submodule.finrank_mono h) (fun _ _ _ _ h ↦ matrixDelta_mono h)
    (fun U _ ↦ (Submodule.finrank_le U).trans_eq (Module.finrank_fintype_fun_eq_card F))
    ⟨⊥, trivial, finrank_bot F (μ → F), matrixDelta_bot⟩
    ⟨⊤, trivial, (finrank_top F (μ → F)).trans (Module.finrank_fintype_fun_eq_card F),
      matrixDelta_top⟩
    (fun U _ hlt ↦ by
      obtain ⟨U', hle, hdim⟩ := exists_ge_and_finrank_succ U
        (by rwa [Module.finrank_fintype_fun_eq_card])
      exact ⟨U', trivial, hle, hdim⟩)
    (fun U _ hpos ↦ by
      obtain ⟨U', hle, hdim⟩ := exists_le_and_finrank_eq U (r := Module.finrank F U - 1) (by omega)
      exact ⟨U', trivial, hle, by omega⟩)
    (fun U _ ↦ finrank_matrixDelta U) (delsarteGMW C) (delsarteDRP C) (delsarteGMW_apply C)
    (fun l ↦ by simp only [delsarteDRP_apply, exists_true_left])

theorem delsarteGMW_eq_sInf_subspaces {F μ ν : Type*} [Field F] [Finite μ] [Finite ν]
    (C : Submodule F (Matrix μ ν F)) {r : ℤ} (hr : r ∈ Set.Icc 0 (Module.finrank F C : ℤ)) :
    delsarteGMW C r = sInf {(Module.finrank F U : ℤ) | (U : Submodule F (μ → F))
      (_ : r ≤ (Module.finrank F ↥(C ⊓ matrixDelta U) : ℤ))} := by
  let _ := Fintype.ofFinite μ; let _ := Fintype.ofFinite ν
  have h := (delsarte_galois_bundle C).1 r hr
  simp only [exists_true_left] at h; exact h
theorem delsarteDRP_eq_sSup_le {F μ ν : Type*} [Field F] [Fintype μ] [Finite ν]
    (C : Submodule F (Matrix μ ν F)) {l : ℤ} (hl : l ∈ Set.Icc 0 (Fintype.card μ : ℤ)) :
    delsarteDRP C l = sSup {(Module.finrank F ↥(C ⊓ matrixDelta U) : ℤ) |
      (U : Submodule F (μ → F)) (_ : (Module.finrank F U : ℤ) ≤ l)} := by
  let _ := Fintype.ofFinite ν
  have h := (delsarte_galois_bundle C).2.1 l hl
  simp only [exists_true_left] at h; exact h
theorem isIntGaloisConnection_delsarte {F μ ν : Type*} [Field F] [Fintype μ] [Finite ν]
    (C : Submodule F (Matrix μ ν F)) :
    IsIntGaloisConnection (Set.Icc 0 (Module.finrank F C : ℤ)) (Set.Icc 0 (Fintype.card μ : ℤ))
      (delsarteGMW C) (delsarteDRP C) := by
  let _ := Fintype.ofFinite ν; exact (delsarte_galois_bundle C).2.2.1
@[simp] theorem delsarteDRP_zero {F μ ν : Type*} [Field F] [Finite μ] [Finite ν]
    (C : Submodule F (Matrix μ ν F)) : delsarteDRP C 0 = 0 := by
  let _ := Fintype.ofFinite μ; let _ := Fintype.ofFinite ν
  exact (delsarte_galois_bundle C).2.2.2.1
theorem delsarteDRP_step_le {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) {l : ℤ} (hl : l ∈ Set.Icc 1 (Fintype.card μ : ℤ)) :
    delsarteDRP C l - delsarteDRP C (l - 1) ≤ (Fintype.card ν : ℤ) :=
  (delsarte_galois_bundle C).2.2.2.2 l hl

end DelsarteGalois

/-! ### Dual code identifications for poset, Hamming, Gabidulin, and Delsarte codes -/

section DualCodeExamples

/-- Dual Delsarte matrix code $C^{\perp} = \{B \in \mathrm{Mat}_{\mu, \nu}(F) \mid
\forall A \in C, \mathrm{tr}(A^{T} B) = 0\}$. -/
def delsarteDual {F μ ν : Type*} [CommSemiring F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) : Submodule F (Matrix μ ν F) where
  carrier := {B : Matrix μ ν F | ∀ A ∈ C, (A.transpose * B).trace = 0}
  add_mem' h₁ h₂ A hA := by rw [Matrix.mul_add, Matrix.trace_add, h₁ A hA, h₂ A hA, add_zero]
  zero_mem' _ _ := by simp
  smul_mem' _ _ hB A hA := by rw [Matrix.mul_smul, Matrix.trace_smul, hB A hA, smul_zero]
theorem delsarteDual_def {F μ ν : Type*} [CommSemiring F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) : (delsarteDual C : Set (Matrix μ ν F)) =
      {B : Matrix μ ν F | ∀ A ∈ C, (A.transpose * B).trace = 0} := by rfl
@[simp, grind =] theorem mem_delsarteDual {F μ ν : Type*} [CommSemiring F] [Fintype μ] [Fintype ν]
    {C : Submodule F (Matrix μ ν F)} {B : Matrix μ ν F} :
    B ∈ delsarteDual C ↔ ∀ A ∈ C, (A.transpose * B).trace = 0 := Iff.rfl

private def matrixUncurryEquiv (F μ ν : Type*) [Semiring F] : Matrix μ ν F ≃ₗ[F] (μ × ν → F) where
  toFun A p := A p.1 p.2
  invFun f i j := f (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private lemma trace_transpose_mul_eq_dotProduct {F μ ν : Type*} [CommSemiring F]
    [Fintype μ] [Fintype ν] (A B : Matrix μ ν F) :
    (A.transpose * B).trace = matrixUncurryEquiv F μ ν A ⬝ᵥ matrixUncurryEquiv F μ ν B := by
  change (∑ j : ν, ∑ i : μ, A i j * B i j) = ∑ p : μ × ν, A p.1 p.2 * B p.1 p.2
  rw [Finset.sum_comm, Fintype.sum_prod_type]
private lemma delsarteDual_eq_map_euclideanDual {F μ ν : Type*} [CommSemiring F]
    [Fintype μ] [Fintype ν] (C : Submodule F (Matrix μ ν F)) :
    delsarteDual C = (Submodule.euclideanDual (C.map (matrixUncurryEquiv F μ ν).toLinearMap)).map
      (matrixUncurryEquiv F μ ν).symm.toLinearMap := by
  ext B
  simp only [mem_delsarteDual, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
    Submodule.mem_euclideanDual, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun hB ↦ ⟨matrixUncurryEquiv F μ ν B,
      fun A hA ↦ (trace_transpose_mul_eq_dotProduct A B).symm.trans (hB A hA),
      (matrixUncurryEquiv F μ ν).symm_apply_apply B⟩,
    by rintro ⟨g, hg, rfl⟩ A hA; simpa [trace_transpose_mul_eq_dotProduct] using hg A hA⟩

/-- Dimension complementation $\dim_F(C) + \dim_F(C^{\perp}) = |\mu| \cdot |\nu|$. -/
theorem finrank_add_finrank_delsarteDual {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) :
    Module.finrank F C + Module.finrank F (delsarteDual C) = Fintype.card μ * Fintype.card ν := by
  rw [delsarteDual_eq_map_euclideanDual, LinearEquiv.finrank_map_eq]
  have h := Submodule.finrank_add_finrank_euclideanDual
    (C.map (matrixUncurryEquiv F μ ν).toLinearMap)
  rwa [LinearEquiv.finrank_map_eq, Fintype.card_prod] at h
@[simp] theorem delsarteDual_delsarteDual {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) : delsarteDual (delsarteDual C) = C := by
  have hle : C ≤ delsarteDual (delsarteDual C) := fun A hA B hB ↦ by
    rw [trace_transpose_mul_eq_dotProduct, dotProduct_comm, ← trace_transpose_mul_eq_dotProduct]
    exact hB A hA
  have h1 := finrank_add_finrank_delsarteDual C
  have h2 := finrank_add_finrank_delsarteDual (delsarteDual C)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
theorem delsarteDual_sup {F μ ν : Type*} [CommSemiring F] [Fintype μ] [Fintype ν]
    (C₁ C₂ : Submodule F (Matrix μ ν F)) :
    delsarteDual (C₁ ⊔ C₂) = delsarteDual C₁ ⊓ delsarteDual C₂ := by
  rw [delsarteDual_eq_map_euclideanDual, Submodule.map_sup, Submodule.euclideanDual_sup,
    Submodule.map_inf _ (matrixUncurryEquiv F μ ν).symm.injective,
    ← delsarteDual_eq_map_euclideanDual, ← delsarteDual_eq_map_euclideanDual]
theorem finrank_delsarteDual_inf_add {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (C Δ : Submodule F (Matrix μ ν F)) :
    Module.finrank F ↥(delsarteDual C ⊓ delsarteDual Δ) + Module.finrank F C +
      Module.finrank F Δ = Fintype.card μ * Fintype.card ν + Module.finrank F ↥(C ⊓ Δ) := by
  rw [← delsarteDual_sup]
  have h1 := finrank_add_finrank_delsarteDual (C ⊔ Δ)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq C Δ
  omega

/-- The trace-orthogonal dual of $\delta(U)$ is $\delta(U^{\perp})$. -/
@[simp] theorem delsarteDual_matrixDelta {F μ ν : Type*} [CommSemiring F] [Fintype μ] [Fintype ν]
    (U : Submodule F (μ → F)) :
    delsarteDual (matrixDelta (ν := ν) U) = matrixDelta (Submodule.euclideanDual U) := by
  classical
  ext B
  simp only [mem_delsarteDual, mem_matrixDelta, matrixColSpace_le_iff,
    Submodule.mem_euclideanDual]
  have htrace : ∀ A : Matrix μ ν F,
      (A.transpose * B).trace = ∑ j : ν, (fun i ↦ A i j) ⬝ᵥ (fun i ↦ B i j) := fun A ↦ by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct]
  refine ⟨fun hB j u hu ↦ ?_, fun hB A hA ↦ ?_⟩
  · let A : Matrix μ ν F := fun i j' ↦ if j' = j then u i else 0
    have hAU : ∀ j' : ν, (fun i ↦ A i j') ∈ U := fun j' ↦ by
      by_cases hj : j' = j; · subst hj; simpa [A] using hu
      convert U.zero_mem using 1; ext i; simp [A, hj]
    have h0 := hB A hAU
    rw [htrace A, Finset.sum_eq_single j] at h0
    · simpa [A] using h0
    · intro j' _ hj'; simp [A, hj']
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · rw [htrace A]; exact Finset.sum_eq_zero fun j _ ↦ hB j (fun i ↦ A i j) (hA j)

/-- Dual poset profile formula $\mathbf{K}_l^{\overline{\mathbf{P}}}(C^{\perp}) =
\mathbf{K}_{|\Omega| - l}^{\mathbf{P}}(C) + l - \dim_F(C)$ for $l \in [0, |\Omega|]$. -/
theorem posetProfileMap_orderDual_euclideanDual {F Ω : Type*} [Field F] [PartialOrder Ω]
    [Fintype Ω] (C : TauCeti.LinearCode F Ω) {l : ℤ} (hl : l ∈ Set.Icc 0 (Fintype.card Ω : ℤ)) :
    posetProfileMap (Ω := Ωᵒᵈ) (Submodule.euclideanDual C) l =
      dualProfile (Fintype.card Ω : ℤ) 1 (Module.finrank F C : ℤ) (posetProfileMap C) l := by
  have huniv : (Set.univ : Set Ω).ncard = Fintype.card Ω :=
    (Set.ncard_univ Ω).trans Nat.card_eq_fintype_card
  refine coding_dualProfile_eq (K := F) (V := Ω → F) (α := Set Ω) (β := Set Ωᵒᵈ)
    (P := IsPosetIdeal) (sz := Set.ncard) (Δ := coordSubspace F) (P' := IsPosetIdeal)
    (sz' := Set.ncard) (Δ' := coordSubspace F) C (Submodule.euclideanDual C) (m := Fintype.card Ω)
    (w := 1) ⟨∅, isPosetIdeal_empty, Set.ncard_empty Ω⟩
    (fun _ hI hlt ↦ exists_isPosetIdeal_superset_ncard_succ_of_lt hI hlt)
    (fun I ↦ OrderDual.ofDual ⁻¹' (Set.univ \ I)) (fun J ↦ OrderDual.toDual ⁻¹' (Set.univ \ J))
    (fun I hI ↦ ?_) (fun J hJ ↦ ⟨isPosetIdeal_orderDual_iff_compl.mpr hJ, by ext x; simp⟩)
    (posetProfileMap_apply C) (posetProfileMap_apply (Ω := Ωᵒᵈ) (Submodule.euclideanDual C)) hl
  have hle : I.ncard ≤ Fintype.card Ω :=
    (Set.ncard_le_ncard (Set.subset_univ I) (Set.toFinite _)).trans_eq huniv
  have himg : OrderDual.ofDual ⁻¹' (Set.univ \ I) = OrderDual.toDual '' (Set.univ \ I) :=
    (OrderDual.toDual.image_eq_preimage_symm _).symm
  have hncard : (OrderDual.ofDual ⁻¹' (Set.univ \ I)).ncard = Fintype.card Ω - I.ncard := by
    rw [himg, Set.ncard_image_of_injective _ OrderDual.toDual.injective,
      Set.ncard_sdiff (Set.subset_univ I), huniv]
  refine ⟨isPosetIdeal_ofDual_compl_iff.mpr hI, hle, hncard, ?_⟩
  have hco : coordSubspace F (OrderDual.ofDual ⁻¹' (Set.univ \ I)) =
      Submodule.euclideanDual (coordSubspace F I) := (euclideanDual_coordSubspace I).symm
  rw [hco]
  have hdim := finrank_euclideanDual_inf_add C (coordSubspace F I)
  rw [finrank_coordSubspace] at hdim; omega

private lemma poset_dual_bundle {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) :
    IsIntGaloisConnection (Set.Icc 0 (1 * (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ)))
      (Set.Icc 0 (Fintype.card Ω : ℤ)) (gpwMap (Ω := Ωᵒᵈ) (Submodule.euclideanDual C))
      (dualProfile (Fintype.card Ω : ℤ) 1 (Module.finrank F C : ℤ) (posetProfileMap C)) ∧
    Set.EqOn (gpwMap (Ω := Ωᵒᵈ) (Submodule.euclideanDual C))
      (dualWeight (Fintype.card Ω : ℤ) 1 (Module.finrank F C : ℤ) (posetProfileMap C))
      (Set.Icc 0 (1 * (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ))) :=
  coding_dual_gc_and_weight (w := 1) (isIntGaloisConnection_gpw_posetProfile C)
    (posetProfileMap_zero C) (fun _ hl ↦ posetProfileMap_step_le C hl)
    (isIntGaloisConnection_gpw_posetProfile (Ω := Ωᵒᵈ) (Submodule.euclideanDual C))
    ((Submodule.finrank_add_finrank_euclideanDual C).trans (one_mul _).symm)
    (fun _ hl ↦ posetProfileMap_orderDual_euclideanDual C hl)

theorem isIntGaloisConnection_gpw_dualProfile {F Ω : Type*} [Field F] [PartialOrder Ω]
    [Fintype Ω] (C : TauCeti.LinearCode F Ω) :
    IsIntGaloisConnection (Set.Icc 0 (1 * (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ)))
      (Set.Icc 0 (Fintype.card Ω : ℤ)) (gpwMap (Ω := Ωᵒᵈ) (Submodule.euclideanDual C))
      (dualProfile (Fintype.card Ω : ℤ) 1 (Module.finrank F C : ℤ) (posetProfileMap C)) :=
  (poset_dual_bundle C).1

/-- Dual generalized poset weight formula $\mathbf{d}_s^{\overline{\mathbf{P}}}(C^{\perp}) =
\tau(s)$ for $s \in [0, |\Omega| - \dim_F(C)]$. -/
theorem gpwMap_orderDual_euclideanDual {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) {s : ℤ}
    (hs : s ∈ Set.Icc 0 ((Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ))) :
    gpwMap (Ω := Ωᵒᵈ) (Submodule.euclideanDual C) s =
      dualWeight (Fintype.card Ω : ℤ) 1 (Module.finrank F C : ℤ) (posetProfileMap C) s :=
  (poset_dual_bundle C).2 (by simpa using hs)

/-- Dual dimension/length profile formula $\mathbf{K}_l(C^{\perp}) =
\mathbf{K}_{|\Omega| - l}(C) + l - \dim_F(C)$ for $l \in [0, |\Omega|]$. -/
theorem dlpMap_euclideanDual {F Ω : Type*} [Field F] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) {l : ℤ} (hl : l ∈ Set.Icc 0 (Fintype.card Ω : ℤ)) :
    dlpMap (Submodule.euclideanDual C) l =
      dualProfile (Fintype.card Ω : ℤ) 1 (Module.finrank F C : ℤ) (dlpMap C) l := by
  have huniv : (Set.univ : Set Ω).ncard = Fintype.card Ω :=
    (Set.ncard_univ Ω).trans Nat.card_eq_fintype_card
  refine coding_dualProfile_eq (K := F) (V := Ω → F) (α := Set Ω) (β := Set Ω)
    (P := fun _ ↦ True) (sz := Set.ncard) (Δ := coordSubspace F) (P' := fun _ ↦ True)
    (sz' := Set.ncard) (Δ' := coordSubspace F) C (Submodule.euclideanDual C) (m := Fintype.card Ω)
    (w := 1) ⟨∅, trivial, Set.ncard_empty Ω⟩
    (fun _ _ hlt ↦ let ⟨J', hs, hc⟩ := exists_set_superset_ncard_succ hlt; ⟨J', trivial, hs, hc⟩)
    (Set.univ \ ·) (Set.univ \ ·) (fun I _ ↦ ?_)
    (fun J _ ↦ ⟨trivial, by rw [sdiff_sdiff_right_self, Set.univ_inter]⟩)
    (fun _ ↦ by simp only [dlpMap_apply, exists_true_left])
    (fun _ ↦ by simp only [dlpMap_apply, exists_true_left]) hl
  have hle : I.ncard ≤ Fintype.card Ω :=
    (Set.ncard_le_ncard (Set.subset_univ I) (Set.toFinite _)).trans_eq huniv
  refine ⟨trivial, hle, by rw [Set.ncard_sdiff (Set.subset_univ I), huniv], ?_⟩
  rw [← euclideanDual_coordSubspace]
  have hdim := finrank_euclideanDual_inf_add C (coordSubspace F I)
  rw [finrank_coordSubspace] at hdim; omega

private lemma hamming_dual_bundle {F Ω : Type*} [Field F] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) :
    IsIntGaloisConnection (Set.Icc 0 (1 * (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ)))
      (Set.Icc 0 (Fintype.card Ω : ℤ)) (ghwMap (Submodule.euclideanDual C))
      (dualProfile (Fintype.card Ω : ℤ) 1 (Module.finrank F C : ℤ) (dlpMap C)) ∧
    Set.EqOn (ghwMap (Submodule.euclideanDual C))
      (dualWeight (Fintype.card Ω : ℤ) 1 (Module.finrank F C : ℤ) (dlpMap C))
      (Set.Icc 0 (1 * (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ))) :=
  coding_dual_gc_and_weight (w := 1) (isIntGaloisConnection_ghw_dlp C) (dlpMap_zero C)
    (fun _ hl ↦ dlpMap_step_le C hl) (isIntGaloisConnection_ghw_dlp (Submodule.euclideanDual C))
    ((Submodule.finrank_add_finrank_euclideanDual C).trans (one_mul _).symm)
    (fun _ hl ↦ dlpMap_euclideanDual C hl)

theorem isIntGaloisConnection_ghw_dualProfile {F Ω : Type*} [Field F] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) :
    IsIntGaloisConnection (Set.Icc 0 (1 * (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ)))
      (Set.Icc 0 (Fintype.card Ω : ℤ)) (ghwMap (Submodule.euclideanDual C))
      (dualProfile (Fintype.card Ω : ℤ) 1 (Module.finrank F C : ℤ) (dlpMap C)) :=
  (hamming_dual_bundle C).1

/-- Dual generalized Hamming weight formula $\mathbf{d}_s(C^{\perp}) = \tau(s)$ for
$s \in [0, |\Omega| - \dim_F(C)]$. -/
theorem ghwMap_euclideanDual {F Ω : Type*} [Field F] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) {s : ℤ}
    (hs : s ∈ Set.Icc 0 ((Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ))) :
    ghwMap (Submodule.euclideanDual C) s =
      dualWeight (Fintype.card Ω : ℤ) 1 (Module.finrank F C : ℤ) (dlpMap C) s :=
  (hamming_dual_bundle C).2 (by simpa using hs)

/-- Dual dimension/intersection profile formula $\mathbf{K}_l^G(C^{\perp}) =
\mathbf{K}_{|\iota| - l}^G(C) + l - \dim_E(C)$ for Gabidulin codes over $E / F$. -/
theorem gabidulinDIP_euclideanDual (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] (C : Submodule E (ι → E)) {l : ℤ} (hl : l ∈ Set.Icc 0 (Fintype.card ι : ℤ)) :
    gabidulinDIP F (Submodule.euclideanDual C) l =
      dualProfile (Fintype.card ι : ℤ) 1 (Module.finrank E C : ℤ) (gabidulinDIP F C) l := by
  refine coding_dualProfile_eq (K := E) (V := ι → E)
    (α := Submodule E (ι → E)) (β := Submodule E (ι → E))
    (P := IsExtClosedSubspace F) (sz := fun V : Submodule E (ι → E) ↦ Module.finrank E V)
    (Δ := fun V ↦ V) (P' := IsExtClosedSubspace F)
    (sz' := fun V : Submodule E (ι → E) ↦ Module.finrank E V) (Δ' := fun V ↦ V)
    C (Submodule.euclideanDual C) (m := Fintype.card ι) (w := 1)
    ⟨⊥, isExtClosedSubspace_bot F, finrank_bot E (ι → E)⟩
    (fun _ hV hlt ↦ exists_extClosed_superset_finrank_succ hV hlt)
    Submodule.euclideanDual Submodule.euclideanDual (fun V hV ↦ ?_)
    (fun V hV ↦ ⟨isExtClosedSubspace_euclideanDual hV, Submodule.euclideanDual_euclideanDual V⟩)
    (gabidulinDIP_apply F C) (gabidulinDIP_apply F (Submodule.euclideanDual C)) hl
  have hdimV := Submodule.finrank_add_finrank_euclideanDual V
  have hgrass := finrank_euclideanDual_inf_add C V
  exact ⟨isExtClosedSubspace_euclideanDual hV, by omega, by omega, by omega⟩

private lemma gabidulin_dual_bundle (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] (C : Submodule E (ι → E)) :
    IsIntGaloisConnection (Set.Icc 0 (1 * (Fintype.card ι : ℤ) - (Module.finrank E C : ℤ)))
      (Set.Icc 0 (Fintype.card ι : ℤ)) (gabidulinGRW F (Submodule.euclideanDual C))
      (dualProfile (Fintype.card ι : ℤ) 1 (Module.finrank E C : ℤ) (gabidulinDIP F C)) ∧
    Set.EqOn (gabidulinGRW F (Submodule.euclideanDual C))
      (dualWeight (Fintype.card ι : ℤ) 1 (Module.finrank E C : ℤ) (gabidulinDIP F C))
      (Set.Icc 0 (1 * (Fintype.card ι : ℤ) - (Module.finrank E C : ℤ))) :=
  coding_dual_gc_and_weight (w := 1) (isIntGaloisConnection_gabidulin F C) (gabidulinDIP_zero F C)
    (fun _ hl ↦ gabidulinDIP_step_le F C hl)
    (isIntGaloisConnection_gabidulin F (Submodule.euclideanDual C))
    ((Submodule.finrank_add_finrank_euclideanDual C).trans (one_mul _).symm)
    (fun _ hl ↦ gabidulinDIP_euclideanDual F C hl)

theorem isIntGaloisConnection_gabidulinGRW_dualProfile (F : Type*) {E ι : Type*} [Field F]
    [Field E] [Algebra F E] [Fintype ι] (C : Submodule E (ι → E)) :
    IsIntGaloisConnection (Set.Icc 0 (1 * (Fintype.card ι : ℤ) - (Module.finrank E C : ℤ)))
      (Set.Icc 0 (Fintype.card ι : ℤ)) (gabidulinGRW F (Submodule.euclideanDual C))
      (dualProfile (Fintype.card ι : ℤ) 1 (Module.finrank E C : ℤ) (gabidulinDIP F C)) :=
  (gabidulin_dual_bundle F C).1

/-- Dual generalized rank weight formula $\mathbf{d}_s^G(C^{\perp}) = \tau(s)$ for Gabidulin codes
over $E / F$ and $s \in [0, |\iota| - \dim_E(C)]$. -/
theorem gabidulinGRW_euclideanDual (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] (C : Submodule E (ι → E)) {s : ℤ}
    (hs : s ∈ Set.Icc 0 ((Fintype.card ι : ℤ) - (Module.finrank E C : ℤ))) :
    gabidulinGRW F (Submodule.euclideanDual C) s =
      dualWeight (Fintype.card ι : ℤ) 1 (Module.finrank E C : ℤ) (gabidulinDIP F C) s :=
  (gabidulin_dual_bundle F C).2 (by simpa using hs)

/-- Dual dimension/rank-support profile formula $\mathbf{K}_l^M(C^{\perp}) =
\mathbf{K}_{|\mu| - l}^M(C) + |\nu| l - \dim_F(C)$ for $l \in [0, |\mu|]$. -/
theorem delsarteDRP_delsarteDual {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) {l : ℤ} (hl : l ∈ Set.Icc 0 (Fintype.card μ : ℤ)) :
    delsarteDRP (delsarteDual C) l =
      dualProfile (Fintype.card μ : ℤ) (Fintype.card ν : ℤ) (Module.finrank F C : ℤ)
        (delsarteDRP C) l := by
  refine coding_dualProfile_eq (K := F) (V := Matrix μ ν F)
    (α := Submodule F (μ → F)) (β := Submodule F (μ → F))
    (P := fun _ ↦ True) (sz := fun U : Submodule F (μ → F) ↦ Module.finrank F U)
    (Δ := matrixDelta (ν := ν)) (P' := fun _ ↦ True)
    (sz' := fun U : Submodule F (μ → F) ↦ Module.finrank F U) (Δ' := matrixDelta (ν := ν))
    C (delsarteDual C) (m := Fintype.card μ) (w := Fintype.card ν)
    ⟨⊥, trivial, finrank_bot F (μ → F)⟩
    (fun U _ hlt ↦ by
      obtain ⟨U', hle, hdim⟩ := exists_ge_and_finrank_succ U
        (by rwa [Module.finrank_fintype_fun_eq_card])
      exact ⟨U', trivial, hle, hdim⟩)
    Submodule.euclideanDual Submodule.euclideanDual (fun U _ ↦ ?_)
    (fun U _ ↦ ⟨trivial, Submodule.euclideanDual_euclideanDual U⟩)
    (fun _ ↦ by simp only [delsarteDRP_apply, exists_true_left])
    (fun _ ↦ by simp only [delsarteDRP_apply, exists_true_left]) hl
  have hdimU := Submodule.finrank_add_finrank_euclideanDual U
  have hgrass := finrank_delsarteDual_inf_add C (matrixDelta (ν := ν) U)
  rw [delsarteDual_matrixDelta, finrank_matrixDelta] at hgrass
  have hmul : Fintype.card ν * (Fintype.card μ - Module.finrank F U) +
      Fintype.card ν * Module.finrank F U = Fintype.card μ * Fintype.card ν := by
    rw [← mul_add, Nat.sub_add_cancel (by omega), mul_comm]
  exact ⟨trivial, by omega, by omega, by omega⟩

private lemma delsarte_dual_bundle {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) :
    IsIntGaloisConnection
      (Set.Icc 0 ((Fintype.card ν : ℤ) * (Fintype.card μ : ℤ) - (Module.finrank F C : ℤ)))
      (Set.Icc 0 (Fintype.card μ : ℤ)) (delsarteGMW (delsarteDual C))
      (dualProfile (Fintype.card μ : ℤ) (Fintype.card ν : ℤ) (Module.finrank F C : ℤ)
        (delsarteDRP C)) ∧
    Set.EqOn (delsarteGMW (delsarteDual C))
      (dualWeight (Fintype.card μ : ℤ) (Fintype.card ν : ℤ) (Module.finrank F C : ℤ)
        (delsarteDRP C))
      (Set.Icc 0 ((Fintype.card ν : ℤ) * (Fintype.card μ : ℤ) - (Module.finrank F C : ℤ))) :=
  coding_dual_gc_and_weight (isIntGaloisConnection_delsarte C) (delsarteDRP_zero C)
    (fun _ hl ↦ delsarteDRP_step_le C hl) (isIntGaloisConnection_delsarte (delsarteDual C))
    ((finrank_add_finrank_delsarteDual C).trans (mul_comm _ _))
    (fun _ hl ↦ delsarteDRP_delsarteDual C hl)

theorem isIntGaloisConnection_delsarteGMW_dualProfile {F μ ν : Type*} [Field F] [Fintype μ]
    [Fintype ν] (C : Submodule F (Matrix μ ν F)) :
    IsIntGaloisConnection
      (Set.Icc 0 ((Fintype.card ν : ℤ) * (Fintype.card μ : ℤ) - (Module.finrank F C : ℤ)))
      (Set.Icc 0 (Fintype.card μ : ℤ)) (delsarteGMW (delsarteDual C))
      (dualProfile (Fintype.card μ : ℤ) (Fintype.card ν : ℤ) (Module.finrank F C : ℤ)
        (delsarteDRP C)) :=
  (delsarte_dual_bundle C).1

/-- Dual generalized matrix weight formula $\mathbf{d}_s^M(C^{\perp}) = \tau(s)$ for Delsarte
matrix codes and $s \in [0, |\nu| \cdot |\mu| - \dim_F(C)]$. -/
theorem delsarteGMW_delsarteDual {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) {s : ℤ}
    (hs : s ∈ Set.Icc 0 ((Fintype.card ν : ℤ) * (Fintype.card μ : ℤ) -
      (Module.finrank F C : ℤ))) :
    delsarteGMW (delsarteDual C) s =
      dualWeight (Fintype.card μ : ℤ) (Fintype.card ν : ℤ) (Module.finrank F C : ℤ)
        (delsarteDRP C) s :=
  (delsarte_dual_bundle C).2 hs

end DualCodeExamples

end Papers.arxiv_2607_02377
