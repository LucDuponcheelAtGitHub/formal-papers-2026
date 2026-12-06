module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Azuaje, Juan Carlos Marrero, Edith
   Padrón, "Fouling maps and polynomial first integrals from symmetric tensor fields",
   arXiv:2607.17407 (v2), https://arxiv.org/abs/2607.17407. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2607_17407.SymmetricTensors
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.EulerField
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
/-! # Homogeneous Functions, Polarization, Hamiltonian Derivatives, and Killing Tensors
Formalizes `ReebCosy.tex` (`arXiv:2607.17407v2`) Section 2 (Eq. (2.2),
Proposition 2.1, Killing tensors) & Section 4.
## Formalization Notes
1. Proposition 2.1(a) (line 250): under `i_{X_H} ω_Q = dH`, `ω_Q = dq^i ∧ dp_i`,
   `X_{f ∘ π_Q} = -∂_{q^m} f ∂_{p_m}` gives `-(i_{df} T)^{\mathrm{hom}}`.
2. Polarization formulas Eq. (2.3) (lines 233–238) & Eq. (4.9) (lines 551–556):
   `T^{\mathrm{hom}}`, `Ψ_T` already include `(k!)⁻¹`, so no outer `(k!)⁻¹` is needed. -/
public section
noncomputable section
namespace Papers.arxiv_2607_17407
open Bundle Set Manifold TauCeti VectorField
open SmoothForm (degreeOneEquiv degreeOneEquiv_mextDeriv_ofFunction evalVectorField
  evalVectorField_apply degreeOneEquiv_apply_apply_vec lieDeriv
  lieDeriv_eq_mextDeriv_interior_of_isClosed interior_apply isClosed_mextDerivₗ coe_ofFunction)
open ContravariantTensor (ext_evalForms isSymmetric_iff isSymmetric_iff_evalForms
  isSymmetric_of_le_one isSymmetric_zero ofMultilinearForms)
open Function (update update_of_ne)
open Finset (mem_filter mem_range mul_sum prod_const smul_sum sum_congr sum_eq_zero sum_filter)
open Equiv (Perm swap)
open scoped ContDiff Manifold Topology
/-! ### Fiberwise scaling, Euler/Liouville identity, polarization, and degree independence -/
private abbrev mkCot {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q] (q : Q)
    (p : TangentSpace I q →L[ℝ] ℝ) : CotangentBundle I Q :=
  TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : Q ↦ TangentSpace I y →L[ℝ] ℝ) q p
section CotangentScale
variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q]
/-- Fiberwise scalar multiplication `α_q ↦ c α_q` on the cotangent bundle `T*Q`. -/
def cotangentScale (c : ℝ) (α : CotangentBundle I Q) : CotangentBundle I Q :=
  TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun q : Q ↦ TangentSpace I q →L[ℝ] ℝ) α.proj (c • α.2)
/-- Base projection of `cotangentScale c α` equals `α.proj`. -/
@[simp] theorem cotangentScale_proj (c : ℝ) (α : CotangentBundle I Q) :
    (cotangentScale c α).proj = α.proj := by cases α; rfl
/-- Fiber covector of `cotangentScale c α` equals `c • α.2`. -/
@[simp] theorem cotangentScale_snd (c : ℝ) (α : CotangentBundle I Q) :
    (cotangentScale c α).2 = c • α.2 := by cases α; rfl
/-- Unit scaling acts as the identity on `T*Q`. -/
@[simp] theorem cotangentScale_one (α : CotangentBundle I Q) :
    cotangentScale 1 α = α := by cases α; simp [cotangentScale]
/-- Associativity of fiberwise scalar multiplication on `T*Q`. -/
theorem cotangentScale_mul (c d : ℝ) (α : CotangentBundle I Q) :
    cotangentScale (c * d) α = cotangentScale c (cotangentScale d α) := by
  cases α; dsimp [cotangentScale]; rw [mul_smul]
end CotangentScale
section MultilinearPolarization
private theorem sum_superset_neg_one_pow {k : ℕ} (R : Finset (Fin k)) :
    (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin k) ↦ R ⊆ s), (-1 : ℝ) ^ (k - s.card)) =
      if R = Finset.univ then 1 else 0 := by
  classical
  rw [← show (∑ t ∈ Rᶜ.powerset, (-1 : ℝ) ^ (Rᶜ.card - t.card)) = if R = Finset.univ then 1 else 0
      from by have h' := Finset.sum_pow_mul_eq_add_pow (1 : ℝ) (-1) Rᶜ
              simp only [one_pow, one_mul, add_neg_cancel] at h'; rw [h']
              by_cases hR : R = Finset.univ <;> simp [hR, Finset.compl_eq_empty_iff]]
  exact Finset.sum_bij (fun s _ ↦ s \ R) (fun _ _ ↦ Finset.mem_powerset.mpr fun _ h ↦
      Finset.mem_compl.mpr (Finset.mem_sdiff.mp h).2) (fun _ h₁ _ h₂ h ↦ by rw [←
      Finset.union_sdiff_of_subset (mem_filter.mp h₁).2, h, Finset.union_sdiff_of_subset
      (mem_filter.mp h₂).2]) (fun t ht ↦ ⟨R ∪ t, mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.subset_union_left⟩, Finset.union_sdiff_cancel_left <| Finset.disjoint_left.mpr fun _
      hx hxt ↦ Finset.mem_compl.mp (Finset.mem_powerset.mp ht hxt) hx⟩) fun s hs ↦ by
    have := Finset.card_sdiff_add_card_eq_card (mem_filter.mp hs).2
    have : R.card + Rᶜ.card = k := by simp
    congr 1; omega
/-- Polarization identity for any symmetric continuous `k`-multilinear map `M : V^k → W`. -/
theorem polarize_continuousMultilinearMap {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] {k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ V) W)
    (hM : ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → V), M (v ∘ σ) = M v) (v : Fin k → V) :
    ((k.factorial : ℝ)⁻¹) • (∑ s : Finset (Fin k),
      ((-1 : ℝ) ^ (k - s.card)) • M (fun _ ↦ ∑ j ∈ s, v j)) = M v := by
  classical
  suffices hsum : (∑ s : Finset (Fin k), ((-1 : ℝ) ^ (k - s.card)) •
      M (fun _ ↦ ∑ j ∈ s, v j)) = (k.factorial : ℝ) • M v by
    rw [hsum, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_smul]
  have h0 (s : Finset (Fin k)) : M (fun _ ↦ ∑ j ∈ s, v j) = ∑ f : Fin k → Fin k,
      if Finset.univ.image f ⊆ s then M (fun i ↦ v (f i)) else 0 := by
    rw [show M (fun _ ↦ ∑ j ∈ s, v j) = ∑ f ∈ Fintype.piFinset (fun _ : Fin k ↦ s),
        M (fun i ↦ v (f i)) by simpa using M.map_sum_finset _ _, ← sum_filter]
    exact sum_congr (by ext f; simp [Fintype.mem_piFinset, Finset.image_subset_iff]) fun _ _ ↦ rfl
  simp_rw [h0, smul_sum, smul_ite, smul_zero]; rw [Finset.sum_comm]
  simp_rw [← sum_filter, ← Finset.sum_smul, sum_superset_neg_one_pow, ite_smul, one_smul,
    zero_smul, ← sum_filter (p := fun f : Fin k → Fin k ↦ Finset.univ.image f = Finset.univ)
      (f := fun f ↦ M (fun i ↦ v (f i)))]
  have hsurj : ∀ f ∈ Finset.univ.filter (fun f : Fin k → Fin k ↦ Finset.univ.image f =
      Finset.univ), Function.Bijective f := fun f hf ↦ Finite.surjective_iff_bijective.mp fun j ↦
    let ⟨i, _, hi⟩ := Finset.mem_image.mp ((mem_filter.mp hf).2 ▸ Finset.mem_univ j); ⟨i, hi⟩
  rw [← Finset.sum_bij (fun (σ : Perm (Fin k)) _ ↦ (σ : Fin k → Fin k)) (fun σ _ ↦ mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.eq_univ_iff_forall.mpr fun j ↦ Finset.mem_image.mpr ⟨σ.symm j,
        Finset.mem_univ _, σ.apply_symm_apply j⟩⟩) (fun _ _ _ _ h ↦ Equiv.ext (congrFun h))
    (fun f hf ↦ ⟨Equiv.ofBijective f (hsurj f hf), Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl]
  simp_rw [show ∀ σ : Perm (Fin k), M (fun i ↦ v (σ i)) = M v from fun σ ↦ hM σ v]
  simp [Fintype.card_perm, ← Nat.cast_smul_eq_nsmul ℝ]
/-- Nonempty-subset polarization for `1 ≤ k` (Eqs. (2.3), (4.9) since `M 0 = 0`). -/
theorem polarize_continuousMultilinearMap_nonempty {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] {k : ℕ} (hk : 1 ≤ k)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ V) W)
    (hM : ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → V), M (v ∘ σ) = M v) (v : Fin k → V) :
    ((k.factorial : ℝ)⁻¹) • (∑ s ∈ Finset.univ.erase (∅ : Finset (Fin k)),
      ((-1 : ℝ) ^ (k - s.card)) • M (fun _ ↦ ∑ j ∈ s, v j)) = M v := by
  rw [← polarize_continuousMultilinearMap M hM v, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅),
    show M (fun _ ↦ ∑ j ∈ (∅ : Finset (Fin k)), v j) = 0 from by
      simpa using M.map_coord_zero ⟨0, by omega⟩ rfl, smul_zero, zero_add]
private theorem eq_zero_of_sum_pow_mul_eq_zero {s : ℕ} (a : ℕ → ℝ)
    (h : ∀ c : ℝ, ∑ k ∈ Finset.range (s + 1), c ^ k * a k = 0) : ∀ k ≤ s, a k = 0 := fun k hk ↦ by
  let P : Polynomial ℝ := ∑ k ∈ Finset.range (s + 1), Polynomial.monomial k (a k)
  have hP : P = 0 := Polynomial.funext fun c ↦ by
    change Polynomial.evalRingHom c P = Polynomial.evalRingHom c 0; rw [map_zero, map_sum]
    simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, mul_comm] using h c
  simpa [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
    Nat.lt_succ_of_le hk] using congrArg (Polynomial.lcoeff ℝ k) hP
private theorem fderiv_prod_apply {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ψ : E₁ × E₂ → F} {x₀ : E₁} {p₀ : E₂} (hΨ : DifferentiableAt ℝ Ψ (x₀, p₀)) (u : E₁)
    (η : E₂) : fderiv ℝ Ψ (x₀, p₀) (u, η) =
      fderiv ℝ (fun x ↦ Ψ (x, p₀)) x₀ u + fderiv ℝ (fun p ↦ Ψ (x₀, p)) p₀ η := by
  have h₁ : HasFDerivAt (fun x ↦ Ψ (x, p₀)) ((fderiv ℝ Ψ (x₀, p₀)).comp (.inl ℝ E₁ E₂)) x₀ :=
    hΨ.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const p₀ x₀))
  have h₂ : HasFDerivAt (fun p ↦ Ψ (x₀, p)) ((fderiv ℝ Ψ (x₀, p₀)).comp (.inr ℝ E₁ E₂)) p₀ :=
    hΨ.hasFDerivAt.comp p₀ ((hasFDerivAt_const x₀ p₀).prodMk (hasFDerivAt_id p₀))
  rw [h₁.fderiv, h₂.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk]; simp
private theorem fderiv_diag_multilinear {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ V) ℝ) (p₀ η : V) :
    fderiv ℝ (fun p : V ↦ M (fun _ ↦ p)) p₀ η = ∑ i : Fin k, M (update (fun _ ↦ p₀) i η) := by
  let diag : V →L[ℝ] (Fin k → V) := ContinuousLinearMap.pi fun _ ↦ .id ℝ V
  have hd : HasFDerivAt (fun p : V ↦ M (fun _ ↦ p)) ((M.linearDeriv (fun _ ↦ p₀)).comp diag) p₀ :=
    (M.hasFDerivAt (fun _ ↦ p₀)).comp p₀ diag.hasFDerivAt
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply]; rfl
end MultilinearPolarization
section FiniteDimHomogeneousAPI
variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q]
  [T2Space Q] [IsManifold I ∞ Q] {k : ℕ}
local notation "𝔛Q" => Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯
local notation "Ω¹Q" => SmoothForm I Q ℝ 1
local notation "𝒯" => ContravariantTensor I Q
/-- Fiberwise `k`-homogeneity `T^{\mathrm{hom}}(c α_q) = c^k T^{\mathrm{hom}}(α_q)` on `T*Q`. -/
theorem hom_cotangentScale (T : 𝒯 k) (c : ℝ) (α : CotangentBundle I Q) :
    hom T (cotangentScale c α) = c ^ k * hom T α := by
  rw [hom_apply, hom_apply, cotangentScale_proj, cotangentScale_snd, show (fun _ : Fin k ↦
      c • α.2) = fun i ↦ c • (fun _ : Fin k ↦ α.2) i from rfl, (T α.proj).map_smul_univ]
  simp [prod_const, smul_eq_mul, mul_left_comm]
/-- Fiberwise `k`-homogeneity `Ψ_T(c α_q) = c^k Ψ_T(α_q)` for a `(k + 1, 0)`-tensor `T`. -/
theorem bundleMapOfTensor_cotangentScale
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) (T : 𝒯 (k + 1)) (c : ℝ)
    (α : CotangentBundle I Q) : (bundleMapOfTensor g T).fiberMap (cotangentScale c α) =
      (c ^ k) • (bundleMapOfTensor g T).fiberMap α := by
  change (bundleMapOfTensor g T).fiberMap (mkCot α.proj (c • α.2)) = _; ext v
  rw [bundleMapOfTensor_fiberMap_apply, smul_apply, bundleMapOfTensor_fiberMap_apply, smul_eq_mul]
  dsimp only [TotalSpace.mk']; rw [show Fin.snoc (α := fun _ ↦ TangentSpace I α.proj →L[ℝ] ℝ)
      (fun _ : Fin k ↦ c • α.2) (g α.proj v) = fun i ↦ (Fin.snoc (α := fun _ ↦ ℝ)
      (fun _ : Fin k ↦ c) 1 i) • Fin.snoc (α := fun _ ↦ TangentSpace I α.proj →L[ℝ] ℝ)
      (fun _ : Fin k ↦ α.2) (g α.proj v) i from by ext i; cases i using Fin.lastCases <;> simp,
    (T α.proj).map_smul_univ, Fin.prod_univ_castSucc]; simp [prod_const, smul_eq_mul, mul_left_comm]
/-- Euler/Liouville equation `Δ(T^{\mathrm{hom}}) = k T^{\mathrm{hom}}`. -/
theorem mvfderiv_hom_eulerField (T : 𝒯 k) (α : CotangentBundle I Q) :
    mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (hom T) α (vectorBundleEulerField I α) =
      (k : ℝ) * hom T α := by
  rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_vectorBundleEulerField
      ((hom T).contMDiff.mdifferentiableAt (by simp)), show ((hom T : CotangentBundle I Q → ℝ) ∘
      fun t : ℝ ↦ (⟨α.proj, t • α.2⟩ : CotangentBundle I Q)) = fun t : ℝ ↦ t ^ k * hom T α from
      funext fun t ↦ hom_cotangentScale T t α, (((hasDerivAt_pow k (1 : ℝ)).mul_const
      (hom T α)).hasFDerivAt.hasMFDerivAt).mfderiv]
  change (1 : ℝ) • ((k : ℝ) * 1 ^ (k - 1) * hom T α) = (k : ℝ) * hom T α; simp
private theorem polarize_hom_finset {T : 𝒯 k} (S : Finset (Finset (Fin k))) (q : Q)
    (ξ : Fin k → TangentSpace I q →L[ℝ] ℝ) (h : ((k.factorial : ℝ)⁻¹) • (∑ s ∈ S,
      ((-1 : ℝ) ^ (k - s.card)) • (T q) (fun _ ↦ ∑ j ∈ s, ξ j)) = T q ξ) :
    (∑ s ∈ S, (-1 : ℝ) ^ (k - s.card) * hom T (mkCot q (∑ j ∈ s, ξ j))) = T q ξ := by
  simp only [smul_eq_mul, mul_sum] at h; refine (sum_congr rfl fun s _ ↦ ?_).trans h
  rw [hom_apply]; dsimp [TotalSpace.mk']; ring
/-- Polarization of `T^{\mathrm{hom}}` recovers a symmetric `(k, 0)`-tensor `T` on `T_q*Q`. -/
theorem polarize_hom_eq {T : 𝒯 k} (hT : T.IsSymmetric) (q : Q)
    (ξ : Fin k → TangentSpace I q →L[ℝ] ℝ) : (∑ s : Finset (Fin k), (-1 : ℝ) ^ (k - s.card) *
      hom T (TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : Q ↦ TangentSpace I y →L[ℝ] ℝ) q
        (∑ j ∈ s, ξ j))) = T q ξ := polarize_hom_finset Finset.univ q ξ
  (polarize_continuousMultilinearMap (T q) ((isSymmetric_iff T).mp hT q) ξ)
/-- Nonempty-subset polarization of `T^{\mathrm{hom}}` for `1 ≤ k` (Eq. (2.3), lines 233–238);
`T^{\mathrm{hom}}` already includes `(k!)⁻¹`, so no outer `(k!)⁻¹` factor is needed. -/
theorem polarize_hom_nonempty_eq {T : 𝒯 k} (hk : 1 ≤ k) (hT : T.IsSymmetric) (q : Q)
    (ξ : Fin k → TangentSpace I q →L[ℝ] ℝ) : (∑ s ∈ Finset.univ.erase (∅ : Finset (Fin k)),
      (-1 : ℝ) ^ (k - s.card) * hom T (TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : Q ↦
        TangentSpace I y →L[ℝ] ℝ) q (∑ j ∈ s, ξ j))) = T q ξ := polarize_hom_finset
  (Finset.univ.erase ∅) q ξ (polarize_continuousMultilinearMap_nonempty hk (T q)
    ((isSymmetric_iff T).mp hT q) ξ)
/-- Including an extra outer `(k!)⁻¹` as in Eq. (2.3) (lines 233–238) scales `T` by `(k!)⁻¹`. -/
theorem polarize_hom_div_factorial_eq {T : 𝒯 k} (hk : 1 ≤ k) (hT : T.IsSymmetric) (q : Q)
    (ξ : Fin k → TangentSpace I q →L[ℝ] ℝ) : ((k.factorial : ℝ)⁻¹) *
        (∑ s ∈ Finset.univ.erase (∅ : Finset (Fin k)), (-1 : ℝ) ^ (k - s.card) *
          hom T (TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : Q ↦ TangentSpace I y →L[ℝ] ℝ) q
            (∑ j ∈ s, ξ j))) = ((k.factorial : ℝ)⁻¹) * T q ξ := by
  rw [polarize_hom_nonempty_eq hk hT q ξ]
/-- Injectivity of `T ↦ T^{\mathrm{hom}}` on symmetric `(k, 0)`-tensor fields (line 241). -/
theorem hom_injective_of_isSymmetric {S T : 𝒯 k} (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (h : hom S = hom T) : S = T := by
  ext q ξ; rw [← polarize_hom_eq hS q ξ, ← polarize_hom_eq hT q ξ, h]
/-- A symmetric `(k, 0)`-tensor field vanishes iff `T^{\mathrm{hom}} = 0` on `T*Q`. -/
theorem hom_eq_zero_iff_of_isSymmetric {T : 𝒯 k} (hT : T.IsSymmetric) : hom T = 0 ↔ T = 0 :=
  ⟨fun h ↦ hom_injective_of_isSymmetric hT isSymmetric_zero (h.trans hom_zero.symm),
    fun h ↦ h ▸ hom_zero⟩
/-- Polarization of `Ψ_T` recovers a symmetric `(k + 1, 0)`-tensor `T` (Eq. (4.9), 551–556). -/
theorem polarize_bundleMapOfTensor_eq
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {T : 𝒯 (k + 1)}
    (hT : T.IsSymmetric) (q : Q) (ξ : Fin k → TangentSpace I q →L[ℝ] ℝ) (v : TangentSpace I q) :
    (∑ s : Finset (Fin k), (-1 : ℝ) ^ (k - s.card) * (bundleMapOfTensor g T).fiberMap
      (TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : Q ↦ TangentSpace I y →L[ℝ] ℝ) q
        (∑ j ∈ s, ξ j)) v) = T q (Fin.snoc ξ (g q v)) := by
  have hup (η : Fin k → TangentSpace I q →L[ℝ] ℝ) (i : Fin k) (z : TangentSpace I q →L[ℝ] ℝ) :
      Fin.snoc (α := fun _ ↦ TangentSpace I q →L[ℝ] ℝ) (update η i z) (g q v) =
        update (Fin.snoc (α := fun _ ↦ TangentSpace I q →L[ℝ] ℝ) η (g q v)) i.castSucc z := by
    ext m; cases m using Fin.lastCases with
    | last => simp [(Fin.castSucc_ne_last i).symm] | cast r => by_cases hr : r = i <;> simp [hr]
  let Mv : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ TangentSpace I q →L[ℝ] ℝ) ℝ :=
    { toFun := fun η ↦ T q (Fin.snoc η (g q v)), map_update_add' := fun η i x y ↦ by
        obtain rfl := Subsingleton.elim ‹DecidableEq (Fin k)› (instDecidableEqFin k)
        rw [hup η i (x + y), hup η i x, hup η i y, (T q).map_update_add],
      map_update_smul' := fun η i c x ↦ by
        obtain rfl := Subsingleton.elim ‹DecidableEq (Fin k)› (instDecidableEqFin k)
        rw [hup η i (c • x), hup η i x, (T q).map_update_smul]; rfl,
      cont := (T q).cont.comp (continuous_pi <| Fin.lastCases (by simp [continuous_const]) fun i ↦
        by simpa only [Fin.snoc_castSucc] using continuous_apply i) }
  have hp := polarize_continuousMultilinearMap Mv (fun σ η ↦ (congrArg (T q) (by ext m; cases m
    using Fin.lastCases <;> simp)).trans ((isSymmetric_iff T).mp hT q ⟨Fin.lastCases (Fin.last k)
    fun i ↦ (σ i).castSucc, Fin.lastCases (Fin.last k) fun i ↦ (σ.symm i).castSucc, fun m ↦ by
    cases m using Fin.lastCases <;> simp, fun m ↦ by cases m using Fin.lastCases <;> simp⟩ _)) ξ
  simp only [smul_eq_mul, mul_sum] at hp; refine (sum_congr rfl fun s _ ↦ ?_).trans hp
  rw [bundleMapOfTensor_fiberMap_apply]; dsimp only [TotalSpace.mk', Mv]
  change (-1 : ℝ) ^ (k - s.card) * ((k.factorial : ℝ)⁻¹ * T q (Fin.snoc _ (g q v))) =
    (k.factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ (k - s.card) * T q (Fin.snoc _ (g q v))); ring
/-- Nonempty-subset polarization of `Ψ_T` for `1 ≤ k` (Eq. (4.9), lines 551–556). -/
theorem polarize_bundleMapOfTensor_nonempty_eq
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {T : 𝒯 (k + 1)} (hk : 1 ≤ k)
    (hT : T.IsSymmetric) (q : Q) (ξ : Fin k → TangentSpace I q →L[ℝ] ℝ) (v : TangentSpace I q) :
    (∑ s ∈ Finset.univ.erase (∅ : Finset (Fin k)), (-1 : ℝ) ^ (k - s.card) *
      (bundleMapOfTensor g T).fiberMap (TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : Q ↦
        TangentSpace I y →L[ℝ] ℝ) q (∑ j ∈ s, ξ j)) v) = T q (Fin.snoc ξ (g q v)) := by
  have hzero : (bundleMapOfTensor g T).fiberMap (mkCot q 0) v = 0 := by
    rw [bundleMapOfTensor_fiberMap_apply]; dsimp only [TotalSpace.mk']
    rw [(T q).map_coord_zero (⟨0, by omega⟩ : Fin k).castSucc (Fin.snoc_castSucc _ _ _), mul_zero]
  rw [← polarize_bundleMapOfTensor_eq g hT q ξ v, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
  simp [hzero]
/-- Injectivity of `T ↦ Ψ_T` on symmetric `(k + 1, 0)`-tensor fields (`ReebCosy.tex`, line 559). -/
theorem bundleMapOfTensor_injective_of_isSymmetric
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {S T : 𝒯 (k + 1)}
    (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (h : bundleMapOfTensor g S = bundleMapOfTensor g T) : S = T := by
  ext q η; rw [← show Fin.snoc (Fin.init η) (g q ((g q).inverse (η (Fin.last k)))) = η from by
      rw [(g.isInvertible q).self_apply_inverse, Fin.snoc_init_self],
    ← polarize_bundleMapOfTensor_eq g hS q _ _, ← polarize_bundleMapOfTensor_eq g hT q _ _, h]
/-- A symmetric `(k + 1, 0)`-tensor field vanishes iff `Ψ_T = 0`. -/
theorem bundleMapOfTensor_eq_zero_iff_of_isSymmetric
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {T : 𝒯 (k + 1)}
    (hT : T.IsSymmetric) : bundleMapOfTensor g T = 0 ↔ T = 0 :=
  ⟨fun h ↦ bundleMapOfTensor_injective_of_isSymmetric g hT isSymmetric_zero
      (h.trans (bundleMapOfTensor_zero g).symm), fun h ↦ h ▸ bundleMapOfTensor_zero g⟩
/-- Fiberwise linear independence of homogeneous functions across degrees `0 ≤ k ≤ s` on `T_q*Q`. -/
theorem sum_hom_eq_zero_iff_fiber {s : ℕ} (F : (k : ℕ) → 𝒯 k) (q : Q) :
    (∀ p : TangentSpace I q →L[ℝ] ℝ, ∑ k ∈ Finset.range (s + 1), hom (F k)
      (TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : Q ↦ TangentSpace I y →L[ℝ] ℝ) q p) = 0) ↔
      ∀ k ≤ s, ∀ p : TangentSpace I q →L[ℝ] ℝ, hom (F k)
        (TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : Q ↦ TangentSpace I y →L[ℝ] ℝ) q p) = 0 :=
  ⟨fun h k hk p ↦ eq_zero_of_sum_pow_mul_eq_zero (fun m ↦ hom (F m) (mkCot q p))
      (fun c ↦ by simp_rw [← hom_cotangentScale]; exact h (c • p)) k hk,
    fun h p ↦ sum_eq_zero fun k hk ↦ h k (Nat.lt_succ_iff.mp (mem_range.mp hk)) p⟩
/-- Global linear independence of homogeneous functions `T_k^{\mathrm{hom}}` for `0 ≤ k ≤ s`. -/
theorem sum_hom_eq_zero_iff {s : ℕ} (F : (k : ℕ) → 𝒯 k) :
    (∀ α : CotangentBundle I Q, ∑ k ∈ Finset.range (s + 1), hom (F k) α = 0) ↔
      ∀ k ≤ s, hom (F k) = 0 := by
  refine ⟨fun h k hk ↦ ?_, fun h α ↦ sum_eq_zero fun k hk ↦ by
    rw [h k (Nat.lt_succ_iff.mp (mem_range.mp hk))]; rfl⟩
  ext α; exact eq_zero_of_sum_pow_mul_eq_zero (fun m ↦ hom (F m) α) (fun c ↦ by
    simpa only [← hom_cotangentScale] using h (cotangentScale c α)) k hk
/-- A finite sum of homogeneous functions of symmetric tensors vanishes iff each tensor vanishes. -/
theorem sum_hom_eq_zero_iff_of_isSymmetric {s : ℕ} (F : (k : ℕ) → 𝒯 k)
    (hF : ∀ k ≤ s, (F k).IsSymmetric) : (∀ α : CotangentBundle I Q,
      ∑ k ∈ Finset.range (s + 1), hom (F k) α = 0) ↔ ∀ k ≤ s, F k = 0 :=
  (sum_hom_eq_zero_iff F).trans <| forall_congr' fun k ↦ imp_congr_right fun hk ↦
    hom_eq_zero_iff_of_isSymmetric (hF k hk)
/-- Linear independence of homogeneous bundle maps `Ψ_{G_k}` across degrees `0 ≤ k ≤ s`. -/
theorem sum_bundleMapOfTensor_eq_zero_iff
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {s : ℕ}
    (G : (k : ℕ) → 𝒯 (k + 1)) : (∑ k ∈ Finset.range (s + 1), bundleMapOfTensor g (G k)) = 0 ↔
      ∀ k ≤ s, bundleMapOfTensor g (G k) = 0 := by
  refine ⟨fun h k hk ↦ ?_, fun h ↦ sum_eq_zero fun k hk ↦
    h k (Nat.lt_succ_iff.mp <| mem_range.mp hk)⟩
  ext α v; refine eq_zero_of_sum_pow_mul_eq_zero (fun m ↦ (bundleMapOfTensor g (G m)).fiberMap α v)
    (fun c ↦ ?_) k hk
  have hc := congrArg (fun Ψ : BundleMapOverId I Q ↦ (Ψ.fiberMap (mkCot α.proj (c • α.2))) v) h
  rw [BundleMapOverId.zero_fiberMap, zero_apply, BundleMapOverId.sum_fiberMap] at hc
  change (∑ i ∈ Finset.range (s + 1), (bundleMapOfTensor g (G i)).fiberMap
    (mkCot α.proj (c • α.2))) v = 0 at hc
  rw [_root_.sum_apply] at hc; refine Eq.trans (sum_congr rfl fun i _ ↦ ?_) hc
  have ht := congrArg (fun φ : TangentSpace I α.proj →L[ℝ] ℝ ↦ φ v)
    (bundleMapOfTensor_cotangentScale g (G i) c α)
  rw [smul_apply, smul_eq_mul] at ht; exact ht.symm
/-- A finite sum of homogeneous bundle maps of symmetric tensors vanishes iff each vanishes. -/
theorem sum_bundleMapOfTensor_eq_zero_iff_of_isSymmetric
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {s : ℕ}
    (G : (k : ℕ) → 𝒯 (k + 1)) (hG : ∀ k ≤ s, (G k).IsSymmetric) :
    (∑ k ∈ Finset.range (s + 1), bundleMapOfTensor g (G k)) = 0 ↔ ∀ k ≤ s, G k = 0 :=
  (sum_bundleMapOfTensor_eq_zero_iff g G).trans <| forall_congr' fun k ↦ imp_congr_right fun hk ↦
    bundleMapOfTensor_eq_zero_iff_of_isSymmetric g (hG k hk)
private theorem domDomCongr_comp {m : ℕ} (U : 𝒯 m) (σ₁ σ₂ : Perm (Fin m)) :
    (U.domDomCongr σ₁).domDomCongr σ₂ = U.domDomCongr (σ₂ * σ₁) := by
  rw [ext_evalForms]; intro _; simp [Function.comp_def]
private theorem totalCovDerivTensor_domDomCongr_of_fix_zero
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {m : ℕ} {T : 𝒯 m}
    (hT : T.IsSymmetric) {ρ : Perm (Fin (m + 1))} (hρ : ρ 0 = 0) :
    (totalCovDerivTensor g T).domDomCongr ρ = totalCovDerivTensor g T := by
  rw [ext_evalForms]; intro α; let ρ' : Perm (Fin m) :=
    ⟨fun i ↦ (ρ i.succ).pred fun h0 ↦ Fin.succ_ne_zero i (ρ.injective (h0.trans hρ.symm)),
     fun i ↦ (ρ.symm i.succ).pred fun h0 ↦ Fin.succ_ne_zero i
       ((by rw [← ρ.apply_symm_apply i.succ, h0] : i.succ = ρ 0).trans hρ),
     fun _ ↦ by simp, fun _ ↦ by simp⟩
  rw [evalForms_domDomCongr, evalForms_totalCovDerivTensor, evalForms_totalCovDerivTensor,
    Function.comp_apply, hρ, show Fin.tail (α ∘ ρ) = Fin.tail α ∘ ρ' by ext i; simp [Fin.tail, ρ']]
  exact ((isSymmetric_iff_evalForms _).mp (hT.covDerivTensor g (sharpOneForm g (α 0)))) ρ' _
/-- Vanishing of `∇ T = 0` is equivalent to `∇_X T = 0` along all `X ∈ 𝔛(Q)`. -/
theorem totalCovDerivTensor_eq_zero_iff_forall_covDerivTensor
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {m : ℕ} (T : 𝒯 m) :
    totalCovDerivTensor g T = 0 ↔ ∀ X : 𝔛Q, covDerivTensor g X T = 0 :=
  ⟨fun h X ↦ by rw [← sharpOneForm_flatVectorField g X, ← contractFirst_totalCovDerivTensor, h,
      ext_evalForms]; intro _; simp, fun h ↦ by rw [ext_evalForms]; intro α; rw
      [evalForms_totalCovDerivTensor, h (sharpOneForm g (α 0)), evalForms_zero, evalForms_zero]⟩
private theorem evalForms_totalCovDerivTensor_swap_succ
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) (T : 𝒯 (k + 1))
    (i : Fin (k + 1)) (α : Fin (k + 2) → Ω¹Q) :
    evalForms ((totalCovDerivTensor g T).domDomCongr (swap 0 i.succ)) α =
      evalForms (covDerivTensor g (sharpOneForm g (α i.succ)) T) (update (Fin.tail α) i (α 0)) := by
  rw [evalForms_domDomCongr, evalForms_totalCovDerivTensor, Function.comp_apply,
    Equiv.swap_apply_left]; congr 1; funext j; by_cases hji : j = i
  · subst hji; simp [Fin.tail]
  · simp only [Fin.tail, Function.comp_apply, update_of_ne hji, Equiv.swap_apply_of_ne_of_ne
      (Fin.succ_ne_zero j) ((Fin.succ_injective _).ne hji)]
/-- For `k ≥ 1` and symmetric `T : 𝒯 (k + 1)`, `R_T = 0` iff `∇ T = 0`. -/
theorem foulingObstruction_eq_zero_iff_totalCovDerivTensor_eq_zero
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {T : 𝒯 (k + 1)}
    (hT : T.IsSymmetric) (hk : 1 ≤ k) :
    foulingObstruction g T = 0 ↔ totalCovDerivTensor g T = 0 := by
  let W := totalCovDerivTensor g T; let sw (j : Fin (k + 2)) := W.domDomCongr (swap 0 j)
  have hS_eq : (∑ j : Fin (k + 2), sw j) = foulingObstruction g T + (2 : ℝ) • W := by
    rw [ext_evalForms]; intro α; dsimp only [sw, W]; rw [evalForms_sum, Fin.sum_univ_succ,
      Equiv.swap_self, evalForms_domDomCongr, show α ∘ (Equiv.refl (Fin (k + 2))) = α from rfl,
      evalForms_add, evalForms_foulingObstruction, evalForms_smul, evalForms_totalCovDerivTensor]
    simp_rw [evalForms_totalCovDerivTensor_swap_succ]; ext q; simp; ring
  refine ⟨fun hR ↦ ?_, fun hW ↦ by
    rw [show (∑ j : Fin (k + 2), sw j) = 0 by rw [ext_evalForms]; intro _; simp [sw, W, hW]]
      at hS_eq; dsimp only [W] at hS_eq; rw [hW, smul_zero, add_zero] at hS_eq; exact hS_eq.symm⟩
  let S : 𝒯 (k + 2) := ∑ j : Fin (k + 2), sw j
  have hS_two : S = (2 : ℝ) • W := by change (∑ j, sw j) = _; rw [hS_eq, hR, zero_add]
  have hS_symm (σ : Perm (Fin (k + 2))) : S.domDomCongr σ = S := by
    rw [show S.domDomCongr σ = ∑ j, (sw j).domDomCongr σ by rw [ext_evalForms]; intro _; simp [S]]
    simp_rw [show ∀ j, (sw j).domDomCongr σ = sw (σ j) from fun j ↦ by
      let ρ : Perm (Fin (k + 2)) := (swap 0 (σ j))⁻¹ * (σ * swap 0 j); dsimp only [sw]
      rw [domDomCongr_comp, show σ * swap 0 j = swap 0 (σ j) * ρ by simp [ρ, ← mul_assoc],
        ← domDomCongr_comp, totalCovDerivTensor_domDomCongr_of_fix_zero g hT (by
          simp [ρ, Equiv.Perm.mul_apply])]]; exact Equiv.sum_comp σ sw
  have hsum_S : (∑ m : Fin (k + 2), S.domDomCongr (swap 0 m)) = ((k + 2 : ℝ) • S) := by
    simp_rw [hS_symm]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_ofNat]
  have hsum_two : (∑ m : Fin (k + 2), S.domDomCongr (swap 0 m)) = (2 : ℝ) • S := by
    rw [hS_two]; simp_rw [show ∀ m, ((2 : ℝ) • W).domDomCongr (swap 0 m) = (2 : ℝ) • sw m from
      fun m ↦ by rw [ext_evalForms]; intro _; simp [sw], ← Finset.smul_sum]
    exact congrArg ((2 : ℝ) • ·) hS_two
  have hkS : (k : ℝ) • S = 0 := by
    simpa using show ((k + 2 : ℝ) - 2) • S = 0 by rw [sub_smul, ← hsum_S, hsum_two, sub_self]
  have hS0 : S = 0 := (smul_eq_zero.mp hkS).resolve_left (by positivity)
  rw [hS0] at hS_two; exact (smul_eq_zero.mp hS_two.symm).resolve_left (by norm_num)
/-- For `k ≥ 1` and symmetric `T : 𝒯 (k + 1)`, `R_T = 0` iff `T` is parallel (`∇_X T = 0`). -/
theorem foulingObstruction_eq_zero_iff_forall_covDerivTensor
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {T : 𝒯 (k + 1)}
    (hT : T.IsSymmetric) (hk : 1 ≤ k) :
    foulingObstruction g T = 0 ↔ ∀ X : 𝔛Q, covDerivTensor g X T = 0 :=
  (foulingObstruction_eq_zero_iff_totalCovDerivTensor_eq_zero g hT hk).trans
    (totalCovDerivTensor_eq_zero_iff_forall_covDerivTensor g T)
end FiniteDimHomogeneousAPI
private theorem exists_unitVectorFieldOnReal :
    ∃ pQ : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)⟯, pQ 0 = (1 : ℝ) :=
  let ⟨Y, hY⟩ := ContMDiffSection.evalLinearMap_surjective (I := 𝓘(ℝ, ℝ)) (F := ℝ)
    (V := TangentSpace 𝓘(ℝ, ℝ)) ∞ (0 : ℝ) (1 : ℝ)
  ⟨Y, by simpa only [ContMDiffSection.evalLinearMap_apply] using hY⟩
/-- Genuine-carrier witness on `Q = ℝ`, `k = 2` showing an extra `(2!)⁻¹` outside `T^{\mathrm{hom}}`
yields `(1 / 2) T(ξ₁, ξ₂) = 1 / 2 ≠ 1 = T(ξ₁, ξ₂)`. -/
theorem polarization_extra_factorial_counterexample :
    ∃ (T : ContravariantTensor 𝓘(ℝ, ℝ) ℝ 2) (ξ : Fin 2 → TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ] ℝ),
      T.IsSymmetric ∧ T 0 ξ = 1 ∧ ((Nat.factorial 2 : ℝ)⁻¹) *
        (∑ s ∈ Finset.univ.erase (∅ : Finset (Fin 2)), (-1 : ℝ) ^ (2 - s.card) * hom T
          (TotalSpace.mk' (ℝ →L[ℝ] ℝ) (E := fun y : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) y →L[ℝ] ℝ) 0
            (∑ j ∈ s, ξ j))) = (2⁻¹ : ℝ) ∧ ((Nat.factorial 2 : ℝ)⁻¹) *
        (∑ s ∈ Finset.univ.erase (∅ : Finset (Fin 2)), (-1 : ℝ) ^ (2 - s.card) * hom T
          (TotalSpace.mk' (ℝ →L[ℝ] ℝ) (E := fun y : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) y →L[ℝ] ℝ) 0
            (∑ j ∈ s, ξ j))) ≠ T 0 ξ := by
  obtain ⟨pQ, hpQ⟩ := exists_unitVectorFieldOnReal; let T : ContravariantTensor 𝓘(ℝ, ℝ) ℝ 2 :=
    ofMultilinearForms (fun α ↦ evalVectorField (α 0) pQ * evalVectorField (α 1) pQ)
      (fun _ i _ _ ↦ by fin_cases i <;> ext _ <;> simp [add_mul, mul_add])
      (fun _ i _ _ ↦ by fin_cases i <;> ext _ <;> simp [mul_assoc, mul_left_comm])
  have hT : T.IsSymmetric := (isSymmetric_iff_evalForms _).mpr fun σ α ↦ by
    simp only [T, evalForms_ofMultilinearForms, Function.comp_apply]
    have h01 : (σ 0).val ≠ (σ 1).val := fun h ↦ σ.injective.ne (by decide) (Fin.ext h)
    have := (σ 0).isLt; have := (σ 1).isLt
    rcases (by omega : (σ 0).val = 0 ∨ (σ 0).val = 1) with h0 | h0
    · rw [show σ 0 = 0 from Fin.ext h0, show σ 1 = 1 from Fin.ext (by omega)]
    · rw [show σ 0 = 1 from Fin.ext h0, show σ 1 = 0 from Fin.ext (by omega), mul_comm]
  let fId : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ := ⟨id, contMDiff_id⟩
  let df := mextDerivₗ 𝓘(ℝ, ℝ) 0 (SmoothForm.ofFunction fId)
  let ξ : Fin 2 → TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ] ℝ := fun _ ↦ degreeOneEquiv df 0
  have hdf0 : degreeOneEquiv df 0 (1 : ℝ) = 1 := by
    let oneT : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ); dsimp only [df]
    rw [degreeOneEquiv_mextDeriv_ofFunction]; change mvfderiv _ fId 0 oneT = 1
    rw [mvfderiv_eq_fderiv_apply]; change fderiv ℝ (id : ℝ → ℝ) 0 (1 : ℝ) = 1; simp
  have hT0 : T 0 ξ = 1 := by
    simpa only [evalForms_apply] using show evalForms T (fun _ ↦ df) 0 = 1 by
      simp [T, evalForms_ofMultilinearForms, evalVectorField_apply, hpQ, hdf0]
  refine ⟨T, ξ, hT, hT0, ?_, ?_⟩ <;>
    · rw [polarize_hom_div_factorial_eq (by decide) hT 0 ξ, hT0]; norm_num [Nat.factorial]
/-! ### Preferred-chart Hamiltonian calculus and Proposition 2.1 -/
section ChartHelpers
variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
local notation "𝒯" => ContravariantTensor I Q
private abbrev cotI (I : ModelWithCorners ℝ E H) := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)
private abbrev cotCh (α : CotangentBundle I Q) := extChartAt (cotI I) α
private def chartCov (α : CotangentBundle I Q) : E →L[ℝ] ℝ := (cotCh α α).2
private def liftCov (q₀ q : Q) : (E →L[ℝ] ℝ) →L[ℝ] (TangentSpace I q →L[ℝ] ℝ) :=
  ContinuousLinearMap.precomp ℝ ((trivializationAt E (TangentSpace I) q₀).continuousLinearMapAt ℝ q)
private theorem liftCov_self (q : Q) (p : E →L[ℝ] ℝ) (v : TangentSpace I q) :
    liftCov q q p v = p v := by
  change p ((trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ q v) = p v
  rw [TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]
private theorem liftCov_chart (α : CotangentBundle I Q) :
    liftCov α.proj α.proj (chartCov α) = α.2 := by
  ext v; let w : E := v; change (cotCh α α).2 ((trivializationAt E (TangentSpace I)
    α.proj).continuousLinearMapAt ℝ α.proj v) = α.2 v
  rw [TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self,
    CotangentBundle.extChartAt_apply]
  exact congrArg α.2 (TauCeti.Manifold.symmL_trivializationAt_self α.proj w)
private theorem extChart_self (α : CotangentBundle I Q) : cotCh α α = (extChartAt I α.proj α.proj,
    chartCov α) := Prod.ext (by rw [CotangentBundle.extChartAt_apply]) rfl
private theorem extChart_symm_self (α : CotangentBundle I Q) (p : E →L[ℝ] ℝ) :
    (cotCh α).symm (extChartAt I α.proj α.proj, p) = mkCot α.proj (liftCov α.proj α.proj p) :=
  (CotangentBundle.extChartAt_symm_apply α p (mem_extChartAt_target α.proj)).trans <| congrArg
    (fun q ↦ mkCot q (liftCov α.proj q p)) ((extChartAt I α.proj).left_inv
      (mem_extChartAt_source α.proj))
private theorem exists_local_df_eq [FiniteDimensional ℝ E] [T2Space Q] [I.Boundaryless]
    (α : CotangentBundle I Q) : ∃ f₀ : C^∞⟮I, Q; ℝ⟯,
      degreeOneEquiv (mextDerivₗ I 0 (SmoothForm.ofFunction f₀)) α.proj = α.2 ∧
      ∀ᶠ x in 𝓝 (extChartAt I α.proj α.proj), (cotCh α).symm (x, chartCov α) =
        mkCot ((extChartAt I α.proj).symm x) (degreeOneEquiv
          (mextDerivₗ I 0 (SmoothForm.ofFunction f₀)) ((extChartAt I α.proj).symm x)) := by
  let chQ := extChartAt I α.proj; have hsrc := chart_source_mem_nhds H α.proj
  obtain ⟨ρ, hρsupp, _⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hsrc).mem_iff.mp hsrc
  let f₀ : C^∞⟮I, Q; ℝ⟯ := ⟨fun y ↦ ρ y * chartCov α (chQ y), fun y ↦ by
    by_cases hy : y ∈ (chartAt H α.proj).source
    · exact ρ.contMDiff.contMDiffAt.mul (((chartCov α).contDiff.contMDiff.comp_contMDiffOn
        (contMDiffOn_extChartAt (I := I)) y hy).contMDiffAt ((chartAt H
        α.proj).open_source.mem_nhds hy))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hy (hρsupp hm)] with z hz
      simp [hz]⟩
  have hf₀_ev : (f₀ : Q → ℝ) =ᶠ[𝓝 α.proj] fun y ↦ chartCov α (chQ y) := by
    filter_upwards [ρ.eventuallyEq_one] with y hy; change ρ y * _ = _; simp [hy]
  have hθ₀_ev : ∀ᶠ y in 𝓝 α.proj, y ∈ (chartAt H α.proj).source ∧ degreeOneEquiv (mextDerivₗ I
      0 (SmoothForm.ofFunction f₀)) y = liftCov α.proj y (chartCov α) := by
    filter_upwards [hsrc, hf₀_ev.eventually_nhds] with y hy hfy
    refine ⟨hy, ?_⟩; rw [degreeOneEquiv_mextDeriv_ofFunction, Filter.EventuallyEq.mvfderiv_eq hfy]
    ext v; have hcomp : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun z ↦ chartCov α (chQ z)) y ((chartCov α).comp
        (mfderiv I 𝓘(ℝ, E) chQ y)) := (chartCov α).hasFDerivAt.hasMFDerivAt.comp y
      (mdifferentiableAt_extChartAt (I := I) (by simpa [extChartAt_source] using hy)).hasMFDerivAt
    rw [mvfderiv_apply_eq_mfderiv_apply, hcomp.mfderiv]; exact congrArg (chartCov α) (congrArg (· v)
      (TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hy).symm)
  refine ⟨f₀, hθ₀_ev.self_of_nhds.2.trans (liftCov_chart α), ?_⟩
  have hcont : Filter.Tendsto chQ.symm (𝓝 (chQ α.proj)) (𝓝 α.proj) := by
    have ht := (continuousAt_extChartAt_symm (I := I) α.proj).tendsto
    rwa [chQ.left_inv (mem_extChartAt_source α.proj)] at ht
  filter_upwards [extChartAt_target_mem_nhds α.proj, hcont.eventually hθ₀_ev] with x hx ⟨_, hθx⟩
  rw [CotangentBundle.extChartAt_symm_apply α (chartCov α) hx, hθx]; rfl
end ChartHelpers
section HamiltonianCalculus
variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace Q]
  [ChartedSpace H Q] [T2Space Q] [IsManifold I ∞ Q]
local notation "𝔛Q" => Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯
local notation "Ω¹Q" => SmoothForm I Q ℝ 1
local notation "𝒯" => ContravariantTensor I Q
private abbrev d₀ (f : C^∞⟮I, Q; ℝ⟯) : Ω¹Q := mextDerivₗ I 0 (SmoothForm.ofFunction f)
private theorem mvfderiv_hom_hamiltonianSection_chart {k : ℕ} (T : 𝒯 k)
    (Ham : C^∞⟮cotI I, CotangentBundle I Q; ℝ⟯) (α : CotangentBundle I Q)
    (u : TangentSpace I α.proj) (φ : Ω¹Q → Q → ℝ) (η₁ : Ω¹Q → Ω¹Q)
    (hHam_x : ∀ f₀ : C^∞⟮I, Q; ℝ⟯, (∀ᶠ x in 𝓝 (extChartAt I α.proj α.proj), (cotCh α).symm
        (x, chartCov α) = mkCot ((extChartAt I α.proj).symm x) (degreeOneEquiv (d₀ f₀)
        ((extChartAt I α.proj).symm x))) → ∀ᶠ x in 𝓝 (extChartAt I α.proj α.proj),
        Ham ((cotCh α).symm (x, chartCov α)) = (φ (d₀ f₀) ∘ (extChartAt I α.proj).symm) x)
    (hHam_p : ∀ δp, fderiv ℝ (fun p ↦ Ham ((cotCh α).symm (extChartAt I α.proj α.proj, p)))
        (chartCov α) δp = δp (u : E))
    (hη₁ : ∀ f₀, degreeOneEquiv (η₁ (d₀ f₀)) α.proj = mvfderiv I (φ (d₀ f₀)) α.proj) :
    ∃ f₀ : C^∞⟮I, Q; ℝ⟯, let θ₀ : Ω¹Q := d₀ f₀; degreeOneEquiv θ₀ α.proj = α.2 ∧
      mvfderiv (cotI I) (hom T) α (hamiltonianSection Ham α) = ((k.factorial : ℝ)⁻¹) * (mvfderiv I
        (evalForms T (fun _ ↦ θ₀)) α.proj u - ∑ i, evalForms T (update (fun _ ↦ θ₀) i (η₁ θ₀))
        α.proj) := by
  let ch := cotCh α; let chQ := extChartAt I α.proj; let x₀ := chQ α.proj; let p₀ := chartCov α
  let cfin := (k.factorial : ℝ)⁻¹; obtain ⟨f₀, hθ₀, hchart⟩ := exists_local_df_eq α
  let θ₀ : Ω¹Q := d₀ f₀; let A : E →L[ℝ] ℝ := fderiv ℝ (φ θ₀ ∘ chQ.symm) x₀; refine ⟨f₀, hθ₀, ?_⟩
  have hdiff (F : C^∞⟮cotI I, CotangentBundle I Q; ℝ⟯) : DifferentiableAt ℝ (F ∘ ch.symm)
      (x₀, p₀) := by rw [← extChart_self α]; exact
    (F.contMDiff.mdifferentiableAt (by simp)).differentiableAt_comp_extChartAt_symm
  have hham : hamiltonianSection Ham α = ((u : E), -A) := by
    let target : E × (E →L[ℝ] ℝ) := ((u : E), -A)
    let actual : E × (E →L[ℝ] ℝ) := hamiltonianSection Ham α; change actual = target
    rw [← sub_eq_zero]; refine (strongDualCotangentSymplecticForm (V := E)).nondegenerate.1
      (actual - target) fun w ↦ ?_
    rw [LinearMap.map_sub₂, sub_eq_zero]; let wT : TangentSpace (cotI I) α := w
    have hw := SmoothTwoForm.isHamiltonianVectorField_iff.mp
      ((CotangentBundle.isSymplectic_symplecticForm
        (I := I) (M := Q)).isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField Ham) α wT
    rw [CotangentBundle.eval₂_symplecticForm, ← hamiltonianSection_apply Ham α] at hw
    have hw' : (strongDualCotangentSymplecticForm (V := E)).toBilinForm actual w =
        mvfderiv (cotI I) Ham α wT := hw
    rw [hw', show mvfderiv (cotI I) Ham α wT = fderiv ℝ (Ham ∘ ch.symm) (x₀, p₀) w from by
        rw [← extChart_self α, ← mvfderiv_eq_fderiv_comp_extChartAt_symm]; rfl,
      fderiv_prod_apply (hdiff Ham) w.1 w.2]; dsimp only [Function.comp_apply, target, θ₀]
    rw [Filter.EventuallyEq.fderiv_eq (hHam_x f₀ hchart), hHam_p w.2]
    change _ = (strongDualCotangentSymplecticForm (V := E)) ((u : E), -A) w
    rw [strongDualCotangentSymplecticForm_apply]; simp [A, chQ, x₀, θ₀, add_comm]
  have hA : liftCov α.proj α.proj A = degreeOneEquiv (η₁ θ₀) α.proj := by
    rw [hη₁ f₀]; ext v; dsimp only [A]
    rw [liftCov_self, ← mvfderiv_eq_fderiv_comp_extChartAt_symm (f := φ θ₀)]; rfl
  let Mchart := (T α.proj).compContinuousLinearMap (fun _ : Fin k ↦ liftCov α.proj α.proj)
  have hx_T : (fun x ↦ hom T (ch.symm (x, p₀))) =ᶠ[𝓝 x₀]
      fun x ↦ cfin * (evalForms T (fun _ ↦ θ₀) ∘ chQ.symm) x := by
    filter_upwards [hchart] with x hx'; rw [hx', hom_apply, Function.comp_apply, evalForms_apply]
  have hmvf : mvfderiv (cotI I) (hom T) α (hamiltonianSection Ham α) =
      fderiv ℝ ((hom T) ∘ ch.symm) (x₀, p₀) ((u : E), -A) := by
    rw [hham, ← extChart_self α, ← mvfderiv_eq_fderiv_comp_extChartAt_symm]; rfl
  rw [hmvf, fderiv_prod_apply (hdiff (hom T)) (u : E) (-A)]; dsimp only [Function.comp_apply]
  rw [show fderiv ℝ (fun x ↦ hom T (ch.symm (x, p₀))) x₀ (u : E) =
      cfin * mvfderiv I (evalForms T (fun _ ↦ θ₀)) α.proj u from by
      rw [hx_T.fderiv_eq, show (fun x ↦ cfin * (evalForms T (fun _ ↦ θ₀) ∘ chQ.symm) x) =
        cfin • (evalForms T (fun _ ↦ θ₀) ∘ chQ.symm) from rfl, fderiv_const_smul_field]
      change cfin * fderiv ℝ (evalForms T (fun _ ↦ θ₀) ∘ chQ.symm) x₀ (u : E) = _
      rw [← mvfderiv_eq_fderiv_comp_extChartAt_symm]; rfl,
    show fderiv ℝ (fun p ↦ hom T (ch.symm (x₀, p))) p₀ (-A) = cfin * (-∑ i : Fin k, evalForms T
        (update (fun _ ↦ θ₀) i (η₁ θ₀)) α.proj) from by
      rw [show (fun p ↦ hom T (ch.symm (x₀, p))) = cfin • fun p ↦ Mchart (fun _ ↦ p) from funext
        fun p ↦ by rw [extChart_symm_self, hom_apply]; rfl, fderiv_const_smul_field]
      change cfin * fderiv ℝ (fun p : E →L[ℝ] ℝ ↦ Mchart (fun _ ↦ p)) p₀ (-A) = _
      rw [fderiv_diag_multilinear Mchart p₀ (-A)]; congr 1; rw [← Finset.sum_neg_distrib]
      refine sum_congr rfl fun i _ ↦ ?_; change (T α.proj) (fun j ↦ liftCov α.proj α.proj
        (update (fun _ ↦ p₀) i (-A) j)) = _
      rw [show (fun j ↦ liftCov α.proj α.proj (update (fun _ ↦ p₀) i (-A) j)) = update
          (fun _ ↦ α.2) i ((-1 : ℝ) • degreeOneEquiv (η₁ θ₀) α.proj) from by ext j; by_cases hj :
          j = i <;> simp [hj, map_neg, hA, p₀, liftCov_chart], (T α.proj).map_update_smul,
        evalForms_apply, show (fun j : Fin k ↦ degreeOneEquiv (update (fun _ ↦ θ₀) i (η₁ θ₀) j)
          α.proj) = update (fun _ ↦ α.2) i (degreeOneEquiv (η₁ θ₀) α.proj) from by
          ext j; by_cases hj : j = i <;> simp [hj, θ₀, hθ₀]]; simp, ← mul_add, sub_eq_add_neg]
private theorem mvfderiv_hom_basic_helper {k : ℕ} (T : 𝒯 k) (f : C^∞⟮I, Q; ℝ⟯)
    (α : CotangentBundle I Q) : mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (hom T) α
      (hamiltonianSection (basicFunction f) α) = ((k.factorial : ℝ)⁻¹) * (-∑ i : Fin k,
        T α.proj (update (fun _ ↦ α.2) i (degreeOneEquiv (mextDerivₗ I 0
          (SmoothForm.ofFunction f)) α.proj))) := by
  obtain ⟨f₀, hθ₀_at, heq⟩ := mvfderiv_hom_hamiltonianSection_chart T (basicFunction f) α 0
    (fun _ ↦ (f : Q → ℝ)) (fun _ ↦ d₀ f) (fun _ _ ↦ by
      filter_upwards [extChartAt_target_mem_nhds α.proj] with x hx
      rw [CotangentBundle.extChartAt_symm_apply α (chartCov α) hx, basicFunction_apply]; rfl)
    (fun δp ↦ by rw [show (fun p : E →L[ℝ] ℝ ↦ basicFunction f ((cotCh α).symm (extChartAt I α.proj
      α.proj, p))) = fun _ ↦ f α.proj from funext fun p ↦ by rw [extChart_symm_self,
      basicFunction_apply], fderiv_const_apply]; change 0 = δp (0 : E); simp)
    (fun _ ↦ degreeOneEquiv_mextDeriv_ofFunction f α.proj)
  rw [heq, map_zero, zero_sub]; congr 2; refine sum_congr rfl fun i _ ↦ ?_
  rw [evalForms_apply]; congr 1; funext j; by_cases hj : j = i <;> simp [hj, hθ₀_at]
/-- **Proposition 2.1(a) at degree `0`** (`ReebCosy.tex`, line 250):
`X_{f ∘ π_Q}(T^{\mathrm{hom}}) = 0` for a `(0, 0)`-tensor `T`. -/
theorem mvfderiv_hom_hamiltonianSection_basicFunction_zero (T : 𝒯 0) (f : C^∞⟮I, Q; ℝ⟯)
    (α : CotangentBundle I Q) : mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (hom T) α
      (hamiltonianSection (basicFunction f) α) = 0 := by rw [mvfderiv_hom_basic_helper]; simp
/-- **Proposition 2.1(a) at degree `k + 1` (repaired sign)** (`ReebCosy.tex`, line 250): `X_{f ∘
π_Q}(T^{\mathrm{hom}}) = -(i_{df} T)^{\mathrm{hom}}` for symmetric
`T : 𝒯 (k + 1)`. -/
theorem mvfderiv_hom_hamiltonianSection_basicFunction_succ {k : ℕ} {T : 𝒯 (k + 1)}
    (hT : T.IsSymmetric) (f : C^∞⟮I, Q; ℝ⟯) (α : CotangentBundle I Q) :
    mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (hom T) α (hamiltonianSection (basicFunction f) α) =
      -hom (contractFirst (mextDerivₗ I 0 (SmoothForm.ofFunction f)) T) α := by
  rw [mvfderiv_hom_basic_helper]; let df := d₀ f
  have hterm (i : Fin (k + 1)) : T α.proj (update (fun _ : Fin (k + 1) ↦ α.2) i
      (degreeOneEquiv df α.proj)) = contractFirst df T α.proj (fun _ : Fin k ↦ α.2) := by
    rw [show update (fun _ : Fin (k + 1) ↦ α.2) i (degreeOneEquiv df α.proj) = Fin.cons
        (degreeOneEquiv df α.proj) (fun _ : Fin k ↦ α.2) ∘ swap 0 i from by
        ext j; by_cases hji : j = i
        · subst hji; simp
        · cases j using Fin.cases with
          | zero => cases i using Fin.cases <;> simp_all [update_of_ne]
          | succ m => rw [update_of_ne hji, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
              (Fin.succ_ne_zero m) hji, Fin.cons_succ], (isSymmetric_iff T).mp hT α.proj (swap 0 i)]
    exact (contractFirst_apply df T _ _).symm
  rw [show (∑ i : Fin (k + 1), T α.proj (update (fun _ : Fin (k + 1) ↦ α.2) i
        (degreeOneEquiv df α.proj))) = (k + 1 : ℝ) * contractFirst df T α.proj _ from by
      rw [sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one], hom_apply, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, mul_inv]; dsimp only [df, d₀]
  field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
/-- **Proposition 2.1(b)** (`ReebCosy.tex`, line 251): for every `(k, 0)`-tensor
`T` and `Y ∈ 𝔛(Q)`, `X_{Y^ℓ}(T^{\mathrm{hom}}) = (L_Y T)^{\mathrm{hom}}`. -/
theorem mvfderiv_hom_hamiltonianSection_linearFunction {k : ℕ} (T : 𝒯 k) (Y : 𝔛Q)
    (α : CotangentBundle I Q) : mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (hom T) α
      (hamiltonianSection (linearFunction Y) α) = hom (lieDerivTensor Y T) α := by
  obtain ⟨f₀, hθ₀_at, heq⟩ := mvfderiv_hom_hamiltonianSection_chart T (linearFunction Y) α
    (Y α.proj) (fun θ ↦ evalVectorField θ Y) (lieDeriv Y)
    (fun _ hch ↦ by filter_upwards [hch] with x hx
                    rw [hx, linearFunction_apply, Function.comp_apply, evalVectorField_apply])
    (fun _ ↦ by rw [show (fun p : E →L[ℝ] ℝ ↦ linearFunction Y ((cotCh α).symm (extChartAt I α.proj
        α.proj, p))) = (ContinuousLinearMap.apply ℝ ℝ (Y α.proj : E) : (E →L[ℝ] ℝ) →L[ℝ] ℝ) from
        funext fun p ↦ by rw [extChart_symm_self, linearFunction_apply]; exact liftCov_self _ _ _,
        ContinuousLinearMap.fderiv]; rfl) (fun f₀ ↦ by
      rw [lieDeriv_eq_mextDeriv_interior_of_isClosed Y (isClosed_mextDerivₗ
        (SmoothForm.ofFunction f₀)), show (d₀ f₀).interior Y = SmoothForm.ofFunction
        (evalVectorField (d₀ f₀) Y) from by
          ext q v; rw [interior_apply, coe_ofFunction, RoughForm.ofFunction_apply,
            evalVectorField_apply, degreeOneEquiv_apply_apply_vec]
          exact congrArg ((d₀ f₀).1 q) (funext fun i ↦ by fin_cases i; rfl)]
      exact degreeOneEquiv_mextDeriv_ofFunction _ _)
  rw [heq, hom_apply, show (fun _ : Fin k ↦ α.2) = fun _ ↦ degreeOneEquiv (d₀ f₀) α.proj from
      funext fun _ ↦ hθ₀_at.symm, ← evalForms_apply, evalForms_lieDerivTensor, ContMDiffMap.coe_sub,
    Pi.sub_apply, ContMDiffMap.coe_sum, Finset.sum_apply, evalVectorField_apply,
    degreeOneEquiv_mextDeriv_ofFunction]
/-- **Geodesic-flow derivative formula**: for any `(k, 0)`-tensor `T` on `(Q, g)`,
`X_K(T^{\mathrm{hom}}) = (k + 1) (\mathrm{Sym}(∇ T))^{\mathrm{hom}}`. -/
theorem mvfderiv_hom_hamiltonianSection_kineticEnergy
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {k : ℕ} (T : 𝒯 k)
    (α : CotangentBundle I Q) : mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (hom T) α
      (hamiltonianSection (kineticEnergy g) α) =
      (k + 1 : ℝ) * hom (symmetrize (totalCovDerivTensor g T)) α := by
  obtain ⟨f₀, hθ₀_at, heq⟩ := mvfderiv_hom_hamiltonianSection_chart T (kineticEnergy g) α
    ((g α.proj).inverse α.2) (fun θ y ↦ (2⁻¹ : ℝ) * g y (sharpOneForm g θ y) (sharpOneForm g θ y))
    (fun θ ↦ covDerivOneForm g (sharpOneForm g θ) θ) (fun f₀ hch ↦ by
      let θ₀ := d₀ f₀; let X := sharpOneForm g θ₀; filter_upwards [hch] with x hx
      rw [hx, kineticEnergy_apply, Function.comp_apply]; dsimp only [TotalSpace.mk']; congr 1
      let y := (extChartAt I α.proj).symm x; change dualMetric g y (degreeOneEquiv θ₀ y) _ =
        g y (X y) (X y); rw [dualMetric_def, ← sharpOneForm_apply g θ₀ y, show g y (X y) =
        degreeOneEquiv θ₀ y from by rw [sharpOneForm_apply, (g.isInvertible y).self_apply_inverse]])
    (fun δp ↦ by
      let Kc := (dualMetricTensor g α.proj).compContinuousLinearMap
        (fun _ : Fin 2 ↦ liftCov α.proj α.proj)
      rw [show (fun p : E →L[ℝ] ℝ ↦ kineticEnergy g ((cotCh α).symm (extChartAt I α.proj α.proj,
          p))) = (2⁻¹ : ℝ) • fun p ↦ Kc (fun _ ↦ p) from funext fun p ↦ by
          rw [extChart_symm_self, kineticEnergy_apply]; simp [Kc, smul_eq_mul],
        fderiv_const_smul_field]; change (2⁻¹ : ℝ) * fderiv ℝ (fun p ↦ Kc (fun _ ↦ p)) _ δp = _
      rw [fderiv_diag_multilinear Kc (chartCov α) δp, Fin.sum_univ_two, show Kc (update
          (fun _ : Fin 2 ↦ chartCov α) 0 δp) = dualMetric g α.proj (liftCov α.proj α.proj δp) α.2
          by simp [Kc, liftCov_chart], show Kc (update (fun _ : Fin 2 ↦ chartCov α) 1 δp) =
          dualMetric g α.proj α.2 (liftCov α.proj α.proj δp) by simp [Kc, liftCov_chart],
        dualMetric_symm g α.proj (liftCov α.proj α.proj δp) α.2, dualMetric_def, liftCov_self]
      ring) (fun f₀ ↦ by
      let θ₀ := d₀ f₀; let X := sharpOneForm g θ₀; rw [show (fun y ↦ (2⁻¹ : ℝ) *
        g y (X y) (X y)) = (2⁻¹ : ℝ) • fun y ↦ g y (X y) (X y) from rfl, mvfderiv_const_smul_field]
      ext v; obtain ⟨Z, hZ⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := E)
        (V := TangentSpace I) ∞ α.proj v
      rw [← show Z α.proj = v by simpa only [ContMDiffSection.evalLinearMap_apply] using hZ,
        degreeOneEquiv_covDerivOneForm, smul_apply, smul_eq_mul]
      have hXd := X.contMDiff.mdifferentiableAt (x := α.proj) (by simp)
      have hZd := Z.contMDiff.mdifferentiableAt (x := α.proj) (by simp)
      have hkosz := g.two_apply_leviCivitaConnection_eq_koszul hXd hXd hZd
      rw [g.koszul_apply] at hkosz
      have hgX (W : (y : Q) → TangentSpace I y) : (fun y ↦ g y (X y) (W y)) = fun y ↦ mvfderiv I f₀
          y (W y) := funext fun y ↦ by
        rw [sharpOneForm_apply, (g.isInvertible y).self_apply_inverse]
        exact congrArg (· (W y)) (degreeOneEquiv_mextDeriv_ofFunction f₀ y)
      let _ : IsManifold I (minSmoothness ℝ 2) Q := IsManifold.of_le (n := ∞) (by simp)
      rw [hgX Z, show (fun y ↦ g y (Z y) (X y)) = fun y ↦ mvfderiv I f₀ y (Z y) from funext
          fun y ↦ (g.apply_comm y _ _).trans (congrFun (hgX Z) y), mlieBracket_self, Pi.zero_apply,
        map_zero, zero_apply, (g.apply_comm α.proj _ _).trans (congrFun (hgX (mlieBracket I X Z))
        α.proj), mvfderiv_mlieBracket (I := I) (𝕜 := ℝ) (F := ℝ) (n := ∞) (f₀.contMDiff α.proj)
        (by simp) hXd hZd, ← hgX X] at hkosz; linarith)
  let θ₀ := d₀ f₀
  rw [heq, ← show evalForms (totalCovDerivTensor g T) (fun _ : Fin (k + 1) ↦ θ₀) α.proj =
      mvfderiv I (evalForms T (fun _ ↦ θ₀)) α.proj ((g α.proj).inverse α.2) - ∑ i : Fin k,
        evalForms T (update (fun _ ↦ θ₀) i (covDerivOneForm g (sharpOneForm g θ₀) θ₀)) α.proj by
      rw [evalForms_totalCovDerivTensor]
      change evalForms (covDerivTensor g (sharpOneForm g θ₀) T) (fun _ : Fin k ↦ θ₀) α.proj = _
      rw [evalForms_covDerivTensor, ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_sum,
        Finset.sum_apply, ContMDiffSection.vectorFieldDerivation_apply_apply, sharpOneForm_apply]
      exact congrArg (fun p ↦ mvfderiv I (evalForms T (fun _ ↦ θ₀)) α.proj
        ((g α.proj).inverse p) - _) hθ₀_at, evalForms_apply, show (fun _ : Fin (k + 1) ↦
      degreeOneEquiv θ₀ α.proj) = fun _ ↦ α.2 from funext fun _ ↦ hθ₀_at, hom_symmetrize,
    hom_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv]
  field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
/-- **Killing Tensor Theorem** (`ReebCosy.tex`, lines 283–285): `T^{\mathrm{hom}}` is a first
integral of `X_K` on `(Q, g)` iff `T` is a Killing tensor (`\mathrm{Sym}(∇ T) = 0`). -/
theorem isFirstIntegral_kineticEnergy_hom_iff_isKillingTensor
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {k : ℕ} (T : 𝒯 k) :
    (∀ α : CotangentBundle I Q, mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (hom T) α
        (hamiltonianSection (kineticEnergy g) α) = 0) ↔ IsKillingTensor g T := by
  simp_rw [mvfderiv_hom_hamiltonianSection_kineticEnergy]; rw [isKillingTensor_iff,
    ← hom_eq_zero_iff_of_isSymmetric (isSymmetric_symmetrize (totalCovDerivTensor g T))]
  exact ⟨fun h ↦ by ext α; exact (mul_eq_zero.mp (h α)).resolve_left (by positivity),
    fun h α ↦ by rw [h]; simp⟩
omit [I.Boundaryless] in
/-- Koszul equivalence between `\mathrm{Sym}(∇ X) = 0` (`k = 1`) and `L_X g = 0`. -/
theorem isKillingTensor_ofVectorField_iff
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) (X : 𝔛Q) :
    IsKillingTensor g (ofVectorField X) ↔
      ∀ Y Z : 𝔛Q, ∀ q : Q, mvfderiv I (fun y ↦ g y (Y y) (Z y)) q (X q) -
        (g q (mlieBracket I X Y q) (Z q) + g q (Y q) (mlieBracket I X Z q)) = 0 := by
  have hlie_eq (Y Z : 𝔛Q) (q : Q) : mvfderiv I (fun y ↦ g y (Y y) (Z y)) q (X q) -
      (g q (mlieBracket I X Y q) (Z q) + g q (Y q) (mlieBracket I X Z q)) =
      2 * evalForms (symmetrize (totalCovDerivTensor g (ofVectorField X)))
        ![flatVectorField g Y, flatVectorField g Z] q := by
    let fY := flatVectorField g Y; let fZ := flatVectorField g Z; let β := ![fY, fZ]
    let nabla := g.leviCivitaConnection; have hX := X.contMDiff.mdifferentiableAt (x := q) (by simp)
    have hY := Y.contMDiff.mdifferentiableAt (x := q) (by simp)
    have hZ := Z.contMDiff.mdifferentiableAt (x := q) (by simp)
    have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
      hY hZ (X q)
    have htors (A B : 𝔛Q) (hA : MDiffAt (fun x ↦ (⟨x, A x⟩ : TangentBundle I Q)) q)
        (hB : MDiffAt (fun x ↦ (⟨x, B x⟩ : TangentBundle I Q)) q) :
        2 * g q (nabla A q (X q)) (B q) - 2 * g q (nabla X q (A q)) (B q) =
          2 * g q (mlieBracket I X A q) (B q) := by
      rw [g.two_apply_leviCivitaConnection_eq_koszul hX hA hB,
        g.two_apply_leviCivitaConnection_eq_koszul hA hX hB]
      exact g.koszul_sub_koszul_swap_first_two
    have htors₁ := htors Y Z hY hZ; have htors₂ := htors Z Y hZ hY
    rw [g.apply_comm q (Y q) (nabla Z q (X q))] at hmc
    rw [show 2 * evalForms (symmetrize (totalCovDerivTensor g (ofVectorField X))) β q =
        g q (nabla X q (Y q)) (Z q) + g q (nabla X q (Z q)) (Y q) from by
        let W := totalCovDerivTensor g (ofVectorField X)
        rw [evalForms_apply, symmetrize_apply]; change 2 * ((Nat.factorial 2 : ℝ)⁻¹ * _) = _
        rw [show (∑ σ : Perm (Fin 2), W q ((fun i ↦ degreeOneEquiv (β i) q) ∘ σ)) = evalForms W β
            q + evalForms W ![fZ, fY] q by
            rw [show (Finset.univ : Finset (Perm (Fin 2))) = {1, swap 0 1} by decide,
              Finset.sum_pair (by decide)]
            exact congrArg₂ (· + ·) (by rw [evalForms_apply]; rfl) (by
              rw [evalForms_apply]; exact congrArg (W q) (funext fun i ↦ by fin_cases i <;> rfl)),
          evalForms_totalCovDerivTensor, evalForms_totalCovDerivTensor]
        simp only [β, Matrix.cons_val_zero, fY, fZ, sharpOneForm_flatVectorField,
          evalForms_covDerivTensor_ofVectorField]
        rw [show Fin.tail β 0 = fZ from rfl, show Fin.tail ![fZ, fY] 0 = fY from rfl,
          degreeOneEquiv_flatVectorField, degreeOneEquiv_flatVectorField, g.apply_comm q (Z q),
          g.apply_comm q (Y q)]; norm_num [Nat.factorial]; ring,
      g.apply_comm q (Y q) (mlieBracket I X Z q)]; linarith
  rw [isKillingTensor_iff, ext_evalForms]; refine ⟨fun h Y Z q ↦ by
    rw [hlie_eq Y Z q, h ![flatVectorField g Y, flatVectorField g Z]]; simp, fun h α ↦ by
    ext q; rw [show α = ![flatVectorField g (sharpOneForm g (α 0)),
      flatVectorField g (sharpOneForm g (α 1))] from by ext i : 1; fin_cases i <;> simp]
    have hz := h (sharpOneForm g (α 0)) (sharpOneForm g (α 1)) q; rw [hlie_eq] at hz
    simp only [evalForms_zero, ContMDiffMap.coe_zero, Pi.zero_apply]; linarith⟩
/-- **Killing Vector Field Theorem** (`ReebCosy.tex`, lines 201–203): `X^ℓ` is a first integral of
the geodesic flow `X_K` on `(Q, g)` iff `X` is a Killing vector field (`L_X g = 0`). -/
theorem isFirstIntegral_kineticEnergy_linearFunction_iff
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) (X : 𝔛Q) :
    (∀ α : CotangentBundle I Q, mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (linearFunction X) α
        (hamiltonianSection (kineticEnergy g) α) = 0) ↔
      ∀ Y Z : 𝔛Q, ∀ q : Q, mvfderiv I (fun y ↦ g y (Y y) (Z y)) q (X q) -
        (g q (mlieBracket I X Y q) (Z q) + g q (Y q) (mlieBracket I X Z q)) = 0 := by
  rw [← hom_ofVectorField, isFirstIntegral_kineticEnergy_hom_iff_isKillingTensor,
    isKillingTensor_ofVectorField_iff]
end HamiltonianCalculus
/-- Genuine-carrier counterexample on `Q = ℝ`, `f(q) = q`, `T = ∂_q` witnessing the minus sign in
`X_{f ∘ π_Q}(T^{\mathrm{hom}}) = -1 ≠ +1 = (i_{df} T)^{\mathrm{hom}}` (Proposition 2.1(a),
`ReebCosy.tex`, line 250). -/
theorem prop_2_1_a_paper_sign_counterexample :
    ∃ (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) (T : ContravariantTensor 𝓘(ℝ, ℝ) ℝ 1)
      (α : CotangentBundle 𝓘(ℝ, ℝ) ℝ), T.IsSymmetric ∧ mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ))
        (hom T) α (hamiltonianSection (basicFunction f) α) = -1 ∧ hom (contractFirst (mextDerivₗ
        𝓘(ℝ, ℝ) 0 (SmoothForm.ofFunction f)) T) α = 1 ∧ mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ))
        (hom T) α (hamiltonianSection (basicFunction f) α) ≠ hom (contractFirst (mextDerivₗ
        𝓘(ℝ, ℝ) 0 (SmoothForm.ofFunction f)) T) α := by
  obtain ⟨pQ, hpQ⟩ := exists_unitVectorFieldOnReal; let f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ := ⟨id, contMDiff_id⟩
  let T := ofVectorField pQ; let α : CotangentBundle 𝓘(ℝ, ℝ) ℝ := TotalSpace.mk' (ℝ →L[ℝ] ℝ) 0 0
  have hT : T.IsSymmetric := isSymmetric_of_le_one le_rfl T
  have hrhs : hom (contractFirst (mextDerivₗ 𝓘(ℝ, ℝ) 0 (SmoothForm.ofFunction f)) T) α = 1 := by
    rw [hom_apply, contractFirst_apply, ofVectorField_apply]; dsimp only [α, TotalSpace.mk']
    rw [Fin.cons_zero, degreeOneEquiv_mextDeriv_ofFunction, hpQ, mvfderiv_eq_fderiv_apply
      (f : ℝ → ℝ) (0 : ℝ) (1 : ℝ)]; change ((Nat.factorial 0 : ℝ)⁻¹) *
      fderiv ℝ (id : ℝ → ℝ) 0 (1 : ℝ) = 1; simp [Nat.factorial]
  exact ⟨f, T, α, hT, by rw [mvfderiv_hom_hamiltonianSection_basicFunction_succ hT f α, hrhs],
    hrhs, by rw [mvfderiv_hom_hamiltonianSection_basicFunction_succ hT f α, hrhs]; norm_num⟩
end Papers.arxiv_2607_17407
