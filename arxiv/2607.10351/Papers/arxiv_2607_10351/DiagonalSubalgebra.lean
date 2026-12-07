module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huynh Viet Khanh, Vo Hoang Thanh, "Matrix
   generators for the unit groups of $L_K(1,d)$", arXiv:2607.10351v1,
   https://arxiv.org/abs/2607.10351v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.Topology.LocallyConstant.Basic
public import Papers.arxiv_2607_10351.LeafSets

/-!
# Cantor-Space Uniform Layers and the Diagonal Subalgebra $\mathcal{D}$

This module develops shared Cantor-space and locally-constant uniform-layer lemmas together with
the diagonal subalgebra $\mathcal{D} \subseteq L_K(1, 2)$ and its isomorphisms with locally
constant functions on $\{0,1\}^{\mathbb{N}}$ from Section 6 of Huynh Viet Khanh and Vo Hoang Thanh,
*Matrix generators for the unit groups of $L_K(1,d)$* (`arXiv:2607.10351v1`), using standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2607_10351.isOpen_cylinder`, `Papers.arxiv_2607_10351.isClosed_cylinder`,
  `Papers.arxiv_2607_10351.isClopen_cylinder`: cylinder sets in `CantorSpace d` are clopen.
* `Papers.arxiv_2607_10351.layerEquiv`, `Papers.arxiv_2607_10351.uniformLayerLeafSet`:
  canonical enumeration and ordered leaf set for the uniform layer $\{0, \dots, d-1\}^N$.
* `Papers.arxiv_2607_10351.exists_uniformLayer_const_of_locallyConstant`,
  `Papers.arxiv_2607_10351.const_on_cylinder_of_le`,
  `Papers.arxiv_2607_10351.locallyConstant_const_on_uniformLayer_of_le`: uniform-layer constancy
  lemmas for locally constant maps on `CantorSpace d`.
* `Papers.arxiv_2607_10351.diagonalSubalgebra`,
  `Papers.arxiv_2607_10351.diagonalSubalgebra_toSubmodule_eq_span`,
  `Papers.arxiv_2607_10351.diagonalSubalgebraAlgEquiv`,
  `Papers.arxiv_2607_10351.diagonalSubalgebraUnitsEquiv`: diagonal subalgebra
  $\mathcal{D} = \mathrm{span}_K\{\alpha \alpha^* : \alpha \in \{0,1\}^*\}$, isomorphism
  $C_{\mathrm{lc}}(\{0,1\}^{\mathbb{N}}, K) \simeq_K \mathcal{D}$, and unit group isomorphism
  $C_{\mathrm{lc}}(\{0,1\}^{\mathbb{N}}, K^\times) \simeq^* \mathcal{D}^\times$.
* `Papers.arxiv_2607_10351.witness_diagonalSubalgebra`: non-vacuity witness instantiating
  `diagonalSubalgebraAlgEquiv ℚ` and `diagonalSubalgebraUnitsEquiv ℚ`.

## Source correspondence

* Section 6 of `arXiv:2607.10351v1`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open TauCeti TauCeti.LeavittPathAlgebra

universe u

namespace Papers.arxiv_2607_10351

/-! ### Cylinder topology and uniform layer leaf sets -/

/-- Every cylinder set `cylinder u` is open in the product topology on `CantorSpace d`. -/
theorem isOpen_cylinder {d : ℕ} (u : Word d) : IsOpen (cylinder u) :=
  PiNat.isOpen_wordCylinder u

/-- Every cylinder set `cylinder u` is closed in the product topology on `CantorSpace d`. -/
theorem isClosed_cylinder {d : ℕ} (u : Word d) : IsClosed (cylinder u) :=
  PiNat.isClosed_wordCylinder u

/-- Every cylinder set `cylinder u` is clopen in the product topology on `CantorSpace d`. -/
theorem isClopen_cylinder {d : ℕ} (u : Word d) : IsClopen (cylinder u) :=
  PiNat.isClopen_wordCylinder u

/-- Canonical enumeration equivalence `Fin (d ^ N) ≃ (Fin N → Fin d)`. -/
noncomputable def layerEquiv (d N : ℕ) : Fin (d ^ N) ≃ (Fin N → Fin d) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- The uniform layer $\{0, \dots, d-1\}^N$ packaged as an ordered $d$-ary leaf set of cardinality
$d^N$. -/
noncomputable def uniformLayerLeafSet (d N : ℕ) : OrderedLeafSet d (d ^ N) where
  word k := List.ofFn (layerEquiv d N k)
  injective a b h := (layerEquiv d N).injective (List.ofFn_injective h)
  isLeafSet := by
    have himg : Finset.univ.image (fun k : Fin (d ^ N) ↦ List.ofFn (layerEquiv d N k)) =
        Finset.univ.image (fun w : Fin N → Fin d ↦ List.ofFn w) := by
      ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨layerEquiv d N k, hk⟩,
        fun ⟨w, hw⟩ ↦ ⟨(layerEquiv d N).symm w, by simpa using hw⟩⟩
    rw [himg]; exact isLeafSet_layer d N

@[simp]
theorem uniformLayerLeafSet_word (d N : ℕ) (k : Fin (d ^ N)) :
    (uniformLayerLeafSet d N).word k = List.ofFn (layerEquiv d N k) := by
  rw [uniformLayerLeafSet]

/-! ### Uniform-layer constancy for locally constant functions -/

/-- Any locally constant map on `CantorSpace d` is constant on all cylinders of some uniform
depth `N`. -/
theorem exists_uniformLayer_const_of_locallyConstant {d : ℕ} {Y : Type*}
    (μ : LocallyConstant (CantorSpace d) Y) :
    ∃ N : ℕ, ∀ w : Fin N → Fin d, ∀ x ∈ cylinder (List.ofFn w),
      ∀ y ∈ cylinder (List.ofFn w), μ x = μ y := by
  have hnbhd : ∀ ξ : CantorSpace d,
      ∃ N_ξ : ℕ, ∀ η ∈ cylinder (List.ofFn fun k : Fin N_ξ ↦ ξ k.val), μ η = μ ξ := by
    intro ξ
    have hopen : IsOpen (μ ⁻¹' {μ ξ}) := μ.isLocallyConstant.isOpen_fiber (μ ξ)
    rw [isOpen_pi_iff] at hopen
    obtain ⟨s, t, hξs, hst⟩ := hopen ξ rfl
    refine ⟨s.sup id + 1, fun η hη ↦ ?_⟩
    apply hst; intro m hm
    have hm_lt : m < s.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)
    have hget := mem_cylinder_iff.mp hη ⟨m, by simp [hm_lt]⟩
    simp only [List.getElem_ofFn] at hget; rw [hget]; exact (hξs m hm).2
  choose N_ξ hN_ξ using hnbhd
  let U : CantorSpace d → Set (CantorSpace d) :=
    fun ξ ↦ cylinder (List.ofFn fun k : Fin (N_ξ ξ) ↦ ξ k.val)
  obtain ⟨F, hF⟩ := CompactSpace.elim_nhds_subcover U fun ξ ↦
    (isOpen_cylinder _).mem_nhds (mem_cylinder_iff.mpr fun k ↦ by simp)
  refine ⟨F.sup N_ξ, fun w x hx y hy ↦ ?_⟩
  obtain ⟨ξ, hξF, hxU⟩ := Set.mem_iUnion₂.mp (by rw [hF]; trivial : x ∈ ⋃ ξ ∈ F, U ξ)
  have hNle : N_ξ ξ ≤ F.sup N_ξ := Finset.le_sup hξF
  have hyU : y ∈ U ξ := mem_cylinder_iff.mpr fun k ↦ by
    have hk_lt : k.val < N_ξ ξ := by simpa using k.isLt
    have hkN : k.val < (List.ofFn w).length := by simp only [List.length_ofFn]; omega
    have hx_ξ := mem_cylinder_iff.mp hxU k
    simp only [List.getElem_ofFn] at hx_ξ ⊢
    rw [mem_cylinder_iff.mp hy ⟨k.val, hkN⟩, ← mem_cylinder_iff.mp hx ⟨k.val, hkN⟩, hx_ξ]
  exact (hN_ξ ξ x hxU).trans (hN_ξ ξ y hyU).symm

/-- Constancy on uniform cylinders of depth `N` passes to any finer depth `M ≥ N`. -/
theorem const_on_cylinder_of_le {d : ℕ} {Y : Type*} (f : LocallyConstant (CantorSpace d) Y)
    {N M : ℕ} (hNM : N ≤ M)
    (hN : ∀ w : Fin N → Fin d, ∀ x ∈ cylinder (List.ofFn w),
      ∀ y ∈ cylinder (List.ofFn w), f x = f y) :
    ∀ w : Fin M → Fin d, ∀ x ∈ cylinder (List.ofFn w),
      ∀ y ∈ cylinder (List.ofFn w), f x = f y := fun w x hx y hy ↦ by
  let w₀ : Fin N → Fin d := fun m ↦ w ⟨m.val, Nat.lt_of_lt_of_le m.isLt hNM⟩
  have hsub : cylinder (List.ofFn w) ⊆ cylinder (List.ofFn w₀) := fun z hz ↦
    mem_cylinder_iff.mpr fun m ↦ by
      have hm0 : m.val < N := by simpa using m.isLt
      have hmM : m.val < (List.ofFn w).length := by simp only [List.length_ofFn]; omega
      simpa [w₀] using mem_cylinder_iff.mp hz ⟨m.val, hmM⟩
  exact hN w₀ x (hsub hx) y (hsub hy)

/-- Specialization of `const_on_cylinder_of_le` to cylinders of `uniformLayerLeafSet d M` with the
canonical constant-zero tail representative. -/
theorem locallyConstant_const_on_uniformLayer_of_le {d : ℕ} [NeZero d] {Y : Type*}
    (μ : LocallyConstant (CantorSpace d) Y) {N M : ℕ} (hNM : N ≤ M)
    (hN : ∀ w : Fin N → Fin d, ∀ x ∈ cylinder (List.ofFn w),
      ∀ y ∈ cylinder (List.ofFn w), μ x = μ y)
    (k : Fin (d ^ M)) (x : CantorSpace d)
    (hx : x ∈ cylinder ((uniformLayerLeafSet d M).word k)) :
    μ x = μ (prependWord ((uniformLayerLeafSet d M).word k) (fun _ ↦ 0)) := by
  rw [uniformLayerLeafSet_word] at hx ⊢
  exact const_on_cylinder_of_le μ hNM hN (layerEquiv d M k) x hx _
    (prependWord_mem_cylinder _ _)

/-! ### Diagonal subalgebra $\mathcal{D} \simeq_K C_{\mathrm{lc}}(\{0,1\}^{\mathbb{N}}, K)$ -/

/-- The diagonal subalgebra
$\mathcal{D} = \mathrm{span}_K\{\alpha \alpha^* : \alpha \in \{0,1\}^*\}$ of $L_K(1, 2)$, defined
as the $K$-subalgebra generated by the cylinder projections $\alpha \alpha^*$. -/
noncomputable def diagonalSubalgebra (K : Type u) [Field K] : Subalgebra K (leavittAlgebra K 2) :=
  Algebra.adjoin K (Set.range fun u : Word 2 ↦ realWord K 2 u * ghostWord K 2 u)

theorem diagonalSubalgebra_def (K : Type u) [Field K] :
    diagonalSubalgebra K =
      Algebra.adjoin K (Set.range fun u : Word 2 ↦ realWord K 2 u * ghostWord K 2 u) := by
  rw [diagonalSubalgebra]

theorem realWord_mul_ghostWord_mem_diagonalSubalgebra (K : Type u) [Field K] (u : Word 2) :
    realWord K 2 u * ghostWord K 2 u ∈ diagonalSubalgebra K := by
  rw [diagonalSubalgebra_def]
  exact Algebra.subset_adjoin ⟨u, rfl⟩

private theorem mul_cylinderProj_eq (K : Type u) [Field K] (u v : Word 2) :
    (realWord K 2 u * ghostWord K 2 u) * (realWord K 2 v * ghostWord K 2 v) =
      if u <+: v then realWord K 2 v * ghostWord K 2 v
      else if v <+: u then realWord K 2 u * ghostWord K 2 u
      else 0 := by
  by_cases huv : u <+: v
  · simp only [huv, ↓reduceIte]
    obtain ⟨w, rfl⟩ := huv
    calc
      (realWord K 2 u * ghostWord K 2 u) * (realWord K 2 (u ++ w) * ghostWord K 2 (u ++ w))
          = realWord K 2 u * (ghostWord K 2 u * realWord K 2 (u ++ w)) *
              ghostWord K 2 (u ++ w) := by simp only [mul_assoc]
      _ = realWord K 2 (u ++ w) * ghostWord K 2 (u ++ w) := by
            rw [ghostWord_mul_realWord_of_prefix_left, ← realWord_append]
  · simp only [huv, ↓reduceIte]
    by_cases hvu : v <+: u
    · simp only [hvu, ↓reduceIte]
      obtain ⟨w, rfl⟩ := hvu
      calc
        (realWord K 2 (v ++ w) * ghostWord K 2 (v ++ w)) * (realWord K 2 v * ghostWord K 2 v)
            = realWord K 2 (v ++ w) * (ghostWord K 2 (v ++ w) * realWord K 2 v) *
                ghostWord K 2 v := by simp only [mul_assoc]
        _ = realWord K 2 (v ++ w) * ghostWord K 2 (v ++ w) := by
              rw [ghostWord_mul_realWord_of_prefix_right, mul_assoc, ← ghostWord_append]
    · simp only [hvu, ↓reduceIte]
      have hincomp : PrefixIncomparable u v := prefixIncomparable_iff.mpr ⟨huv, hvu⟩
      calc
        (realWord K 2 u * ghostWord K 2 u) * (realWord K 2 v * ghostWord K 2 v)
            = realWord K 2 u * (ghostWord K 2 u * realWord K 2 v) * ghostWord K 2 v := by
              simp only [mul_assoc]
        _ = 0 := by rw [ghostWord_mul_realWord_of_incomparable hincomp, mul_zero, zero_mul]

/-- The underlying $K$-submodule of `diagonalSubalgebra K` equals the $K$-linear span of
$\{\alpha \alpha^* : \alpha \in \{0,1\}^*\}$. -/
theorem diagonalSubalgebra_toSubmodule_eq_span (K : Type u) [Field K] :
    (diagonalSubalgebra K).toSubmodule =
      Submodule.span K (Set.range fun u : Word 2 ↦ realWord K 2 u * ghostWord K 2 u) := by
  let S : Set (leavittAlgebra K 2) :=
    Set.range fun u : Word 2 ↦ realWord K 2 u * ghostWord K 2 u
  let M : Submodule K (leavittAlgebra K 2) := Submodule.span K S
  have h1 : (1 : leavittAlgebra K 2) ∈ M := Submodule.subset_span ⟨[], by simp⟩
  have hmul : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M := by
    intro a ha
    refine Submodule.span_induction ?_ (fun _ _ ↦ by rw [zero_mul]; exact M.zero_mem)
      (fun x y _ _ ihx ihy b hb ↦ by rw [add_mul]; exact M.add_mem (ihx b hb) (ihy b hb))
      (fun c x _ ihx b hb ↦ by rw [smul_mul_assoc]; exact M.smul_mem c (ihx b hb)) ha
    rintro _ ⟨u, rfl⟩ b hb
    refine Submodule.span_induction ?_ (by rw [mul_zero]; exact M.zero_mem)
      (fun x y _ _ hx hy ↦ by rw [mul_add]; exact M.add_mem hx hy)
      (fun c x _ hx ↦ by rw [mul_smul_comm]; exact M.smul_mem c hx) hb
    rintro _ ⟨v, rfl⟩
    rw [mul_cylinderProj_eq]
    split_ifs
    · exact Submodule.subset_span ⟨v, rfl⟩
    · exact Submodule.subset_span ⟨u, rfl⟩
    · exact M.zero_mem
  let A : Subalgebra K (leavittAlgebra K 2) :=
    { M with
      one_mem' := h1
      mul_mem' := fun {a b} ha hb ↦ hmul a ha b hb
      algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]; exact M.smul_mem r h1 }
  exact le_antisymm (fun _ hx ↦ Algebra.adjoin_le (show S ⊆ A from Submodule.subset_span) hx)
    (Submodule.span_le.mpr (show S ⊆ (diagonalSubalgebra K).toSubmodule from Algebra.subset_adjoin))

private theorem prefixIncomparable_list_ofFn {d N : ℕ} {w w' : Fin N → Fin d} (h : w ≠ w') :
    PrefixIncomparable (List.ofFn w) (List.ofFn w') := by
  rw [prefixIncomparable_iff]
  refine ⟨fun hp ↦ h ?_, fun hp ↦ h ?_⟩
  · exact List.ofFn_injective
      (List.ext_getElem (by simp) fun i hi _ ↦ (List.prefix_iff_getElem.mp hp).2 i hi)
  · exact (List.ofFn_injective
      (List.ext_getElem (by simp) fun i hi _ ↦ (List.prefix_iff_getElem.mp hp).2 i hi)).symm

private noncomputable def diagonalLayerSum (K : Type u) [Field K]
    (f : LocallyConstant (CantorSpace 2) K) (N : ℕ) : leavittAlgebra K 2 :=
  ∑ w : Fin N → Fin 2,
    f (prependWord (List.ofFn w) (fun _ ↦ 0)) •
      (realWord K 2 (List.ofFn w) * ghostWord K 2 (List.ofFn w))

private theorem diagonalLayerSum_eq_of_le (K : Type u) [Field K]
    (f : LocallyConstant (CantorSpace 2) K) {N : ℕ}
    (hN : ∀ w : Fin N → Fin 2, ∀ x ∈ cylinder (List.ofFn w),
      ∀ y ∈ cylinder (List.ofFn w), f x = f y) (k : ℕ) :
    diagonalLayerSum K f N = diagonalLayerSum K f (N + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hNk := const_on_cylinder_of_le f (Nat.le_add_right N k) hN
    rw [ih]; dsimp only [diagonalLayerSum]
    have hexp : ∀ w : Fin (N + k) → Fin 2,
        f (prependWord (List.ofFn w) (fun _ ↦ 0)) •
          (realWord K 2 (List.ofFn w) * ghostWord K 2 (List.ofFn w)) =
        ∑ c : Fin 2, f (prependWord (List.ofFn w ++ [c]) (fun _ ↦ 0)) •
          (realWord K 2 (List.ofFn w ++ [c]) * ghostWord K 2 (List.ofFn w ++ [c])) := fun w ↦ by
      have href := realWord_mul_ghostWord_eq_sum_layer K (List.ofFn w) (List.ofFn w) 1
      have h1 : (∑ g : Fin 1 → Fin 2,
          realWord K 2 (List.ofFn w ++ List.ofFn g) *
            ghostWord K 2 (List.ofFn w ++ List.ofFn g)) =
          ∑ c : Fin 2, realWord K 2 (List.ofFn w ++ [c]) *
            ghostWord K 2 (List.ofFn w ++ [c]) := by
        refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ fun g ↦ ?_
        rw [show List.ofFn g = [g 0] from List.ext_getElem (by simp) fun i hi _ ↦ by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; rfl]; rfl
      rw [h1] at href; rw [href, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hNk w _ (prependWord_mem_cylinder _ _) _
        (cylinder_subset_cylinder_of_prefix ⟨[c], rfl⟩ (prependWord_mem_cylinder _ _))]
    simp_rw [hexp, ← Fintype.sum_prod_type']
    let snocFun : (Fin (N + k) → Fin 2) × Fin 2 → (Fin (N + k + 1) → Fin 2) :=
      fun ⟨w, c⟩ m ↦ if hm : m.val < N + k then w ⟨m.val, hm⟩ else c
    let snocEquiv : (Fin (N + k) → Fin 2) × Fin 2 ≃ (Fin (N + k + 1) → Fin 2) :=
      { toFun := snocFun
        invFun := fun w ↦ (fun i ↦ w ⟨i.val, by omega⟩, w ⟨N + k, by omega⟩)
        left_inv := fun ⟨w, c⟩ ↦
          Prod.ext (funext fun i ↦ by simp [snocFun, i.isLt]) (by simp [snocFun])
        right_inv := fun w ↦ funext fun m ↦ by
          simp only [snocFun]; split_ifs with hm
          · rfl
          · congr 1; ext; dsimp only; omega }
    refine Fintype.sum_equiv snocEquiv _ _ fun ⟨w, c⟩ ↦ ?_
    have hofFn : List.ofFn (snocFun (w, c)) = List.ofFn w ++ [c] :=
      List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by
        simp only [List.getElem_ofFn, snocFun]
        by_cases hi : i < N + k
        · simp [hi, List.getElem_append_left (by simp [hi] : i < (List.ofFn w).length)]
        · have hieq : i = N + k := by simp at hi₁; omega
          subst hieq; simp [List.getElem_append_right (by simp : (List.ofFn w).length ≤ N + k)]
    change _ = _ ; rw [show snocEquiv (w, c) = snocFun (w, c) from rfl, hofFn]

private theorem diagonalLayerSum_eq_of_const (K : Type u) [Field K]
    (f : LocallyConstant (CantorSpace 2) K) {N M : ℕ}
    (hN : ∀ w : Fin N → Fin 2, ∀ x ∈ cylinder (List.ofFn w),
      ∀ y ∈ cylinder (List.ofFn w), f x = f y)
    (hM : ∀ w : Fin M → Fin 2, ∀ x ∈ cylinder (List.ofFn w),
      ∀ y ∈ cylinder (List.ofFn w), f x = f y) :
    diagonalLayerSum K f N = diagonalLayerSum K f M := by
  have h1 := diagonalLayerSum_eq_of_le K f hN (max N M - N)
  have h2 := diagonalLayerSum_eq_of_le K f hM (max N M - M)
  rw [show N + (max N M - N) = max N M by omega] at h1
  rw [show M + (max N M - M) = max N M by omega] at h2
  exact h1.trans h2.symm

private theorem const_on_cylinder_max {Y : Type*}
    (f g : LocallyConstant (CantorSpace 2) Y) :
    ∃ M : ℕ,
      (∀ w : Fin M → Fin 2, ∀ x ∈ cylinder (List.ofFn w),
        ∀ y ∈ cylinder (List.ofFn w), f x = f y) ∧
      (∀ w : Fin M → Fin 2, ∀ x ∈ cylinder (List.ofFn w),
        ∀ y ∈ cylinder (List.ofFn w), g x = g y) := by
  let Nf := (exists_uniformLayer_const_of_locallyConstant f).choose
  let Ng := (exists_uniformLayer_const_of_locallyConstant g).choose
  exact ⟨max Nf Ng,
    const_on_cylinder_of_le f (le_max_left Nf Ng)
      (exists_uniformLayer_const_of_locallyConstant f).choose_spec,
    const_on_cylinder_of_le g (le_max_right Nf Ng)
      (exists_uniformLayer_const_of_locallyConstant g).choose_spec⟩

private theorem diagonalLayerSum_const (K : Type u) [Field K]
    (f : LocallyConstant (CantorSpace 2) K) (c : K) (hf : ∀ x, f x = c) :
    diagonalLayerSum K f (exists_uniformLayer_const_of_locallyConstant f).choose = c • 1 := by
  have h0 := diagonalLayerSum_eq_of_const K f (M := 0)
    (exists_uniformLayer_const_of_locallyConstant f).choose_spec
    (fun _ x _ y _ ↦ by rw [hf, hf])
  rw [h0]
  simp [diagonalLayerSum, hf]

private noncomputable def diagonalSubalgebraAlgHom (K : Type u) [Field K] :
    LocallyConstant (CantorSpace 2) K →ₐ[K] leavittAlgebra K 2 where
  toFun f := diagonalLayerSum K f (exists_uniformLayer_const_of_locallyConstant f).choose
  map_one' := by
    exact (diagonalLayerSum_const K 1 1 fun _ ↦ rfl).trans (one_smul _ _)
  map_mul' f g := by
    obtain ⟨M, hfM, hgM⟩ := const_on_cylinder_max f g
    have hfgM : ∀ w : Fin M → Fin 2, ∀ x ∈ cylinder (List.ofFn w),
        ∀ y ∈ cylinder (List.ofFn w), (f * g) x = (f * g) y := fun w x hx y hy ↦ by
      simp [LocallyConstant.mul_apply, hfM w x hx y hy, hgM w x hx y hy]
    rw [diagonalLayerSum_eq_of_const K (f * g)
          (exists_uniformLayer_const_of_locallyConstant (f * g)).choose_spec hfgM,
        diagonalLayerSum_eq_of_const K f
          (exists_uniformLayer_const_of_locallyConstant f).choose_spec hfM,
        diagonalLayerSum_eq_of_const K g
          (exists_uniformLayer_const_of_locallyConstant g).choose_spec hgM]
    dsimp only [diagonalLayerSum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single w]
    · rw [LocallyConstant.mul_apply, smul_mul_smul_comm, mul_cylinderProj_eq]
      simp only [List.prefix_rfl, ↓reduceIte]
    · intro w' _ hww'
      have hincomp := prefixIncomparable_iff.mp (prefixIncomparable_list_ofFn hww'.symm)
      rw [smul_mul_smul_comm, mul_cylinderProj_eq]
      simp only [hincomp.1, hincomp.2, ↓reduceIte, smul_zero]
    · intro hw; exact absurd (Finset.mem_univ w) hw
  map_zero' := by
    exact (diagonalLayerSum_const K 0 0 fun _ ↦ rfl).trans (zero_smul _ _)
  map_add' f g := by
    obtain ⟨M, hfM, hgM⟩ := const_on_cylinder_max f g
    have hfgM : ∀ w : Fin M → Fin 2, ∀ x ∈ cylinder (List.ofFn w),
        ∀ y ∈ cylinder (List.ofFn w), (f + g) x = (f + g) y := fun w x hx y hy ↦ by
      simp [LocallyConstant.add_apply, hfM w x hx y hy, hgM w x hx y hy]
    rw [diagonalLayerSum_eq_of_const K (f + g)
          (exists_uniformLayer_const_of_locallyConstant (f + g)).choose_spec hfgM,
        diagonalLayerSum_eq_of_const K f
          (exists_uniformLayer_const_of_locallyConstant f).choose_spec hfM,
        diagonalLayerSum_eq_of_const K g
          (exists_uniformLayer_const_of_locallyConstant g).choose_spec hgM]
    simp [diagonalLayerSum, LocallyConstant.add_apply, add_smul, Finset.sum_add_distrib]
  commutes' r := by
    have hconst : ∀ x : CantorSpace 2,
        ((Algebra.ofId K (LocallyConstant (CantorSpace 2) K)) r) x = r := fun _ ↦ rfl
    exact (diagonalLayerSum_const K _ r hconst).trans (Algebra.algebraMap_eq_smul_one r).symm

private theorem diagonalSubalgebraAlgHom_charFn (K : Type u) [Field K] (u : Word 2) :
    diagonalSubalgebraAlgHom K (LocallyConstant.charFn K (isClopen_cylinder u)) =
      realWord K 2 u * ghostWord K 2 u := by
  let ind : LocallyConstant (CantorSpace 2) K := LocallyConstant.charFn K (isClopen_cylinder u)
  have hconst_u : ∀ w : Fin u.length → Fin 2, ∀ x ∈ cylinder (List.ofFn w),
      ∀ y ∈ cylinder (List.ofFn w), ind x = ind y := fun w x hx y hy ↦ by
    have hiff : ∀ z ∈ cylinder (List.ofFn w), (z ∈ cylinder u ↔ List.ofFn w = u) :=
      fun z hz ↦ ⟨fun hzu ↦ List.ext_getElem (by simp) fun k hk₁ hk₂ ↦
        (mem_cylinder_iff.mp hz ⟨k, hk₁⟩).symm.trans (mem_cylinder_iff.mp hzu ⟨k, hk₂⟩),
        fun heq ↦ heq ▸ hz⟩
    by_cases hwu : List.ofFn w = u
    · exact ((LocallyConstant.charFn_eq_one K x (isClopen_cylinder u)).mpr
        ((hiff x hx).mpr hwu)).trans ((LocallyConstant.charFn_eq_one K y
          (isClopen_cylinder u)).mpr ((hiff y hy).mpr hwu)).symm
    · exact ((LocallyConstant.charFn_eq_zero K x (isClopen_cylinder u)).mpr
        (mt (hiff x hx).mp hwu)).trans ((LocallyConstant.charFn_eq_zero K y
          (isClopen_cylinder u)).mpr (mt (hiff y hy).mp hwu)).symm
  change diagonalLayerSum K ind (exists_uniformLayer_const_of_locallyConstant ind).choose = _
  rw [diagonalLayerSum_eq_of_const K ind
    (exists_uniformLayer_const_of_locallyConstant ind).choose_spec hconst_u]
  dsimp only [diagonalLayerSum]
  let w₀ : Fin u.length → Fin 2 := fun k ↦ u[k.val]
  have hw₀ : List.ofFn w₀ = u := List.ext_getElem (by simp [w₀]) fun i _ _ ↦ by simp [w₀]
  rw [Finset.sum_eq_single w₀]
  · have hmem : prependWord (List.ofFn w₀) (fun _ ↦ 0) ∈ cylinder u := by
      rw [hw₀]; exact prependWord_mem_cylinder u (fun _ ↦ 0)
    have h1 : ind (prependWord (List.ofFn w₀) (fun _ ↦ 0)) = 1 :=
      (LocallyConstant.charFn_eq_one K _ (isClopen_cylinder u)).mpr hmem
    rw [h1, one_smul, hw₀]
  · intro w _ hww₀
    have hnot : prependWord (List.ofFn w) (fun _ ↦ 0) ∉ cylinder u := fun hmem ↦ hww₀ <| by
      funext k
      have h1 := mem_cylinder_iff.mp (prependWord_mem_cylinder (List.ofFn w) (fun _ ↦ 0))
        ⟨k.val, by have := List.length_ofFn (f := w); omega⟩
      have h2 := mem_cylinder_iff.mp hmem ⟨k.val, k.isLt⟩
      simpa [w₀] using h1.symm.trans h2
    have h0 : ind (prependWord (List.ofFn w) (fun _ ↦ 0)) = 0 :=
      (LocallyConstant.charFn_eq_zero K _ (isClopen_cylinder u)).mpr hnot
    rw [h0, zero_smul]
  · intro h; exact absurd (Finset.mem_univ w₀) h

/-- Unital $K$-algebra isomorphism $C_{\mathrm{lc}}(\{0,1\}^{\mathbb{N}}, K) \simeq_K \mathcal{D}$
sending the indicator $1_{Z(\alpha)}$ of a cylinder to $\alpha \alpha^*$ (Section 6 of
`arXiv:2607.10351v1`). -/
noncomputable def diagonalSubalgebraAlgEquiv (K : Type u) [Field K] :
    LocallyConstant (CantorSpace 2) K ≃ₐ[K] diagonalSubalgebra K := by
  let toL := diagonalSubalgebraAlgHom K
  have htoL_mem : ∀ f : LocallyConstant (CantorSpace 2) K, toL f ∈ diagonalSubalgebra K := fun f ↦
    Subalgebra.sum_mem _ fun w _ ↦
      Subalgebra.smul_mem _ (realWord_mul_ghostWord_mem_diagonalSubalgebra K (List.ofFn w)) _
  have htoL_inj : Function.Injective toL := by
    rw [injective_iff_map_eq_zero]; intro f hf; ext ξ
    let N := (exists_uniformLayer_const_of_locallyConstant f).choose
    let w₀ : Fin N → Fin 2 := fun k ↦ ξ k.val
    have hξ : ξ ∈ cylinder (List.ofFn w₀) := mem_cylinder_iff.mpr fun k ↦ by simp [w₀]
    have hconst : f ξ = f (prependWord (List.ofFn w₀) (fun _ ↦ 0)) :=
      (exists_uniformLayer_const_of_locallyConstant f).choose_spec w₀ _ hξ _
        (prependWord_mem_cylinder _ _)
    have hmul : toL f * realWord K 2 (List.ofFn w₀) =
        f (prependWord (List.ofFn w₀) (fun _ ↦ 0)) • realWord K 2 (List.ofFn w₀) := by
      change diagonalLayerSum K f N * realWord K 2 (List.ofFn w₀) = _
      dsimp only [diagonalLayerSum]
      rw [Finset.sum_mul, Finset.sum_eq_single w₀]
      · rw [smul_mul_assoc, mul_assoc, ghostWord_mul_realWord_self, mul_one]
      · intro w _ hww₀
        rw [smul_mul_assoc, mul_assoc,
          ghostWord_mul_realWord_of_incomparable (prefixIncomparable_list_ofFn hww₀),
          mul_zero, smul_zero]
      · intro hw₀; exact absurd (Finset.mem_univ w₀) hw₀
    rw [hf, zero_mul] at hmul
    have hcoeff := linearIndependent_iff'.mp (linearIndependent_realWord K (by decide : 2 ≤ 2))
      {List.ofFn w₀} (fun _ ↦ f (prependWord (List.ofFn w₀) (fun _ ↦ 0)))
      (by simpa using hmul.symm) (List.ofFn w₀) (Finset.mem_singleton_self _)
    simp [hconst, hcoeff]
  have hrange : toL.range = diagonalSubalgebra K := by
    refine le_antisymm (fun _ ⟨f, hf⟩ ↦ hf ▸ htoL_mem f) ?_
    rw [diagonalSubalgebra_def, Algebra.adjoin_le_iff]
    rintro _ ⟨u, rfl⟩
    exact ⟨LocallyConstant.charFn K (isClopen_cylinder u), diagonalSubalgebraAlgHom_charFn K u⟩
  exact (AlgEquiv.ofInjective toL htoL_inj).trans (Subalgebra.equivOfEq _ _ hrange)

theorem coe_diagonalSubalgebraAlgEquiv_of_const (K : Type u) [Field K]
    (f : LocallyConstant (CantorSpace 2) K) {N : ℕ}
    (hN : ∀ w : Fin N → Fin 2, ∀ x ∈ cylinder (List.ofFn w),
      ∀ y ∈ cylinder (List.ofFn w), f x = f y) :
    ((diagonalSubalgebraAlgEquiv K f : diagonalSubalgebra K) : leavittAlgebra K 2) =
      ∑ w : Fin N → Fin 2,
        f (prependWord (List.ofFn w) (fun _ ↦ 0)) •
          (realWord K 2 (List.ofFn w) * ghostWord K 2 (List.ofFn w)) := by
  change diagonalSubalgebraAlgHom K f = diagonalLayerSum K f N
  exact diagonalLayerSum_eq_of_const K f
    (exists_uniformLayer_const_of_locallyConstant f).choose_spec hN

theorem diagonalSubalgebraAlgEquiv_charFn (K : Type u) [Field K] (u : Word 2) :
    ((diagonalSubalgebraAlgEquiv K (LocallyConstant.charFn K (isClopen_cylinder u)) :
      diagonalSubalgebra K) : leavittAlgebra K 2) =
      realWord K 2 u * ghostWord K 2 u :=
  diagonalSubalgebraAlgHom_charFn K u

/-- Group isomorphism $C_{\mathrm{lc}}(\{0,1\}^{\mathbb{N}}, K^\times) \simeq^* \mathcal{D}^\times$
identifying locally constant $K^\times$-valued functions on the Cantor space with units of the
diagonal subalgebra (Section 6 of `arXiv:2607.10351v1`). -/
noncomputable def diagonalSubalgebraUnitsEquiv (K : Type u) [Field K] :
    LocallyConstant (CantorSpace 2) Kˣ ≃* (diagonalSubalgebra K)ˣ := by
  let invUnits (u : (LocallyConstant (CantorSpace 2) K)ˣ) (x : CantorSpace 2) : Kˣ :=
    { val := u.val x
      inv := u.inv x
      val_inv := by
        simpa only [LocallyConstant.mul_apply, LocallyConstant.one_apply] using
          congrArg (fun f : LocallyConstant _ K ↦ f x) u.val_inv
      inv_val := by
        simpa only [LocallyConstant.mul_apply, LocallyConstant.one_apply] using
          congrArg (fun f : LocallyConstant _ K ↦ f x) u.inv_val }
  let eUnits : LocallyConstant (CantorSpace 2) Kˣ ≃* (LocallyConstant (CantorSpace 2) K)ˣ :=
    { toFun := fun μ ↦
        { val := μ.map Units.val
          inv := μ⁻¹.map Units.val
          val_inv := by ext x; simp
          inv_val := by ext x; simp }
      invFun := fun u ↦
        { toFun := invUnits u
          isLocallyConstant := fun s ↦ by
            have hpre : invUnits u ⁻¹' s = u.val ⁻¹' (Units.val '' s) := by
              ext x; simp only [Set.mem_preimage, Set.mem_image]
              exact ⟨fun hx ↦ ⟨invUnits u x, hx, rfl⟩,
                fun ⟨y, hys, hyval⟩ ↦ (Units.ext hyval : y = invUnits u x) ▸ hys⟩
            rw [hpre]; exact u.val.isLocallyConstant (Units.val '' s) }
      left_inv := fun μ ↦ by ext x; rfl
      right_inv := fun u ↦ by ext x; rfl
      map_mul' := fun μ₁ μ₂ ↦ by ext x; rfl }
  exact eUnits.trans (Units.mapEquiv (diagonalSubalgebraAlgEquiv K).toRingEquiv.toMulEquiv)

theorem coe_diagonalSubalgebraUnitsEquiv_apply (K : Type u) [Field K]
    (μ : LocallyConstant (CantorSpace 2) Kˣ) :
    (((diagonalSubalgebraUnitsEquiv K μ : (diagonalSubalgebra K)ˣ) :
      diagonalSubalgebra K) : leavittAlgebra K 2) =
      ((diagonalSubalgebraAlgEquiv K (μ.map Units.val) : diagonalSubalgebra K) :
        leavittAlgebra K 2) := by
  rw [diagonalSubalgebraUnitsEquiv]
  rfl

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness instantiating `diagonalSubalgebraAlgEquiv ℚ` and
`diagonalSubalgebraUnitsEquiv ℚ` on the cylinder indicator of `[0]`. -/
theorem witness_diagonalSubalgebra :
    (let ind : LocallyConstant (CantorSpace 2) ℚ :=
        LocallyConstant.charFn ℚ (isClopen_cylinder ([0] : Word 2));
      ind ≠ 0 ∧ ind ≠ 1 ∧
        ((diagonalSubalgebraAlgEquiv ℚ ind : diagonalSubalgebra ℚ) : leavittAlgebra ℚ 2) =
          realWord ℚ 2 [0] * ghostWord ℚ 2 [0]) ∧
      (let u₂ : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num);
        let μ : LocallyConstant (CantorSpace 2) ℚˣ :=
          (LocallyConstant.const (CantorSpace 2) u₂).mulIndicator
            (isClopen_cylinder ([0] : Word 2));
        μ ≠ 1 ∧
          diagonalSubalgebraUnitsEquiv ℚ μ ≠ 1 ∧
          (((diagonalSubalgebraUnitsEquiv ℚ μ : (diagonalSubalgebra ℚ)ˣ) :
            diagonalSubalgebra ℚ) : leavittAlgebra ℚ 2) =
            1 + realWord ℚ 2 [0] * ghostWord ℚ 2 [0]) := by
  let hcl := isClopen_cylinder ([0] : Word 2)
  let ind : LocallyConstant (CantorSpace 2) ℚ := LocallyConstant.charFn ℚ hcl
  let u₂ : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  let μ₀ : LocallyConstant (CantorSpace 2) ℚˣ := LocallyConstant.const (CantorSpace 2) u₂
  let μ : LocallyConstant (CantorSpace 2) ℚˣ := μ₀.mulIndicator hcl
  have hmem0 : (fun _ : ℕ ↦ (0 : Fin 2)) ∈ cylinder ([0] : Word 2) :=
    mem_cylinder_iff.mpr fun k ↦ by fin_cases k; rfl
  have hnot1 : (fun _ : ℕ ↦ (1 : Fin 2)) ∉ cylinder ([0] : Word 2) := fun h ↦
    absurd (mem_cylinder_iff.mp h ⟨0, by decide⟩) (by decide)
  have hind_ne0 : ind ≠ 0 := fun h ↦ one_ne_zero <|
    ((LocallyConstant.charFn_eq_one ℚ _ hcl).mpr hmem0).symm.trans
      (by simpa using congrArg (fun f : LocallyConstant (CantorSpace 2) ℚ ↦ f (fun _ ↦ 0)) h)
  have hind_ne1 : ind ≠ 1 := fun h ↦ zero_ne_one <|
    ((LocallyConstant.charFn_eq_zero ℚ _ hcl).mpr hnot1).symm.trans
      (by simpa using congrArg (fun f : LocallyConstant (CantorSpace 2) ℚ ↦ f (fun _ ↦ 1)) h)
  have hμ_ne1 : μ ≠ 1 := fun h ↦ by
    have hval : (u₂ : ℚ) = 1 := congrArg Units.val <|
      (μ₀.mulIndicator_of_mem hcl hmem0).symm.trans
        (congrArg (fun f : LocallyConstant (CantorSpace 2) ℚˣ ↦ f (fun _ ↦ 0)) h)
    norm_num [u₂] at hval
  have hmap : μ.map Units.val = 1 + ind := by
    ext ξ
    rw [LocallyConstant.map_apply, Function.comp_apply, LocallyConstant.add_apply,
      LocallyConstant.one_apply]
    by_cases hξ : ξ ∈ cylinder ([0] : Word 2)
    · rw [μ₀.mulIndicator_of_mem hcl hξ, (LocallyConstant.charFn_eq_one ℚ ξ hcl).mpr hξ]
      norm_num [μ₀, u₂]
    · rw [μ₀.mulIndicator_of_notMem hcl hξ, (LocallyConstant.charFn_eq_zero ℚ ξ hcl).mpr hξ]
      norm_num
  have hadd : diagonalSubalgebraAlgEquiv ℚ (1 + ind) = 1 + diagonalSubalgebraAlgEquiv ℚ ind := by
    have h1 : diagonalSubalgebraAlgEquiv ℚ (1 + ind) =
        diagonalSubalgebraAlgEquiv ℚ 1 + diagonalSubalgebraAlgEquiv ℚ ind :=
      (diagonalSubalgebraAlgEquiv ℚ).map_add' 1 ind
    have h2 : diagonalSubalgebraAlgEquiv ℚ 1 = 1 :=
      (diagonalSubalgebraAlgEquiv ℚ).toRingEquiv.map_one
    rw [h1, h2]
  refine ⟨⟨hind_ne0, hind_ne1, diagonalSubalgebraAlgEquiv_charFn ℚ [0]⟩, hμ_ne1, ?_, ?_⟩
  · exact fun h ↦ hμ_ne1 ((diagonalSubalgebraUnitsEquiv ℚ).injective (h.trans (map_one _).symm))
  · rw [coe_diagonalSubalgebraUnitsEquiv_apply, hmap, hadd, Subalgebra.coe_add,
      Subalgebra.coe_one, diagonalSubalgebraAlgEquiv_charFn]

end Papers.arxiv_2607_10351

end
