module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Wildt, Wolfgang Nowak, "Fast
   Karhunen-Loève Expansions via FFT-Accelerated Toeplitz Operators", arXiv:2609.26459,
   https://arxiv.org/abs/2609.26459v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
import Papers.arxiv_2609_26459.KrylovSubstitution

/-!
# $C_4$-Symmetry Eigenvalue Multiplicity and Straddling-Rank Lower Bounds

General linear-algebraic and spectral counting mechanism for $C_4$-invariant symmetric matrices
used in Section 3 (`lines 427--440`) of `arXiv:2609.26459`:

1. **Permutation isometries and multiplicity $\ge 2$**: `permIsometry`,
   `permIsometry_commutes_of_apply_perm`, `c4_odd_eigenvector_orthogonal_pair`,
   `finrank_eigenspace_ge_two_of_perm_ne_pm`, and `c4_exists_multiplicity_ge_two`.
2. **Quantitative straddling-rank count**: `c4_odd_subspace_finrank_ge_half` and
   `c4_fixedPointFree_straddling_count` prove that when $\sigma^4 = \mathrm{id}$ and $\sigma^2$ is
   fixed-point-free on a finite index set $I$, the odd-$C_4$ subspace $\ker(R^2 + I)$ has
   dimension at least $|I|/2$, every eigenspace of $K|_{W_{\mathrm{odd}}}$ has even dimension, and
   $K$ possesses at least $\lfloor |I|/4 \rfloor$ distinct straddling truncation ranks
   $0 < m < |I|$ where $\lambda_m = \lambda_{m+1}$.

## Main declarations

- `permIsometry`, `permIsometry_apply`, `permIsometry_commutes_of_apply_perm`.
- `c4_odd_eigenvector_orthogonal_pair`, `finrank_eigenspace_ge_two_of_perm_ne_pm`,
  `c4_exists_multiplicity_ge_two`.
- `c4_odd_subspace_finrank_ge_half`, `c4_fixedPointFree_straddling_count`.

## Source correspondence

- `fft_kld.tex` (`arXiv:2609.26459`): Section 3 (lines 427--440).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_26459

open Matrix
open scoped InnerProductSpace RealInnerProductSpace

section C4Symmetry

/-- Orthogonal permutation linear isometric equivalence on `EuclideanSpace ℝ I` induced by
`σ : I ≃ I`, acting via `(permIsometry σ v) i = v (σ.symm i)`. -/
@[expose] noncomputable def permIsometry {I : Type*} [Fintype I] (σ : I ≃ I) :
    EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ I where
  toFun v := WithLp.toLp 2 (fun i ↦ v (σ.symm i))
  invFun v := WithLp.toLp 2 (fun i ↦ v (σ i))
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.real_norm_sq_eq]
    exact Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl

@[simp, grind =]
theorem permIsometry_apply {I : Type*} [Fintype I] (σ : I ≃ I) (v : EuclideanSpace ℝ I) (i : I) :
    permIsometry σ v i = v (σ.symm i) := rfl

/-- If `K (σ i) (σ j) = K i j` for all `i, j`, then `K.toEuclideanLin` commutes with
`permIsometry σ`. -/
theorem permIsometry_commutes_of_apply_perm {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} {σ : I ≃ I} (hKσ : ∀ i j, K (σ i) (σ j) = K i j)
    (v : EuclideanSpace ℝ I) :
    permIsometry σ (K.toEuclideanLin v) = K.toEuclideanLin (permIsometry σ v) := by
  ext i; simp only [permIsometry_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  calc ∑ j : I, K (σ.symm i) j * v j
      = ∑ k : I, K (σ.symm i) (σ.symm k) * v (σ.symm k) :=
        (Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl).symm
    _ = ∑ k : I, K i k * v (σ.symm k) := Finset.sum_congr rfl fun k _ ↦ by
        simpa only [Equiv.apply_symm_apply] using
          congrArg (· * v (σ.symm k)) (hKσ (σ.symm i) (σ.symm k)).symm

private lemma finrank_eigenspace_ge_two_of_pair {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} {u v : EuclideanSpace ℝ I} {μ : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (horth : ⟪u, v⟫_ℝ = 0) (hKu : K.toEuclideanLin u = μ • u)
    (hKv : K.toEuclideanLin v = μ • v) :
    2 ≤ Module.finrank ℝ (Module.End.eigenspace K.toEuclideanLin μ) := by
  have hvu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  have horth2 : Orthonormal ℝ ![u, v] := orthonormal_iff_ite.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [hu, hv, horth, hvu]
  have hle : Submodule.span ℝ (Set.range ![u, v]) ≤ Module.End.eigenspace K.toEuclideanLin μ := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [hKu, hKv]
  have hspan := finrank_span_eq_card horth2.linearIndependent
  rw [Fintype.card_fin] at hspan
  exact le_of_eq_of_le hspan.symm (Submodule.finrank_mono hle)

/-- **Odd-$C_4$ orthogonal eigenvector pairing**: if `K` commutes with `σ` and `u` is a unit
`μ`-eigenvector satisfying `permIsometry σ (permIsometry σ u) = -u`, then `permIsometry σ u` is an
orthogonal unit `μ`-eigenvector and `2 ≤ finrank ℝ (eigenspace K.toEuclideanLin μ)`. -/
theorem c4_odd_eigenvector_orthogonal_pair {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} {σ : I ≃ I} (hKσ : ∀ i j, K (σ i) (σ j) = K i j)
    {u : EuclideanSpace ℝ I} {μ : ℝ} (hu : ‖u‖ = 1) (hKeig : K.toEuclideanLin u = μ • u)
    (hodd : permIsometry σ (permIsometry σ u) = -u) :
    let v := permIsometry σ u
    ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧ K.toEuclideanLin v = μ • v ∧
      2 ≤ Module.finrank ℝ (Module.End.eigenspace K.toEuclideanLin μ) := by
  intro v
  have hv_norm : ‖v‖ = 1 := ((permIsometry σ).norm_map u).trans hu
  have horth : ⟪u, v⟫_ℝ = 0 := by
    have h1 : ⟪u, v⟫_ℝ = ⟪permIsometry σ u, permIsometry σ v⟫_ℝ :=
      ((permIsometry σ).inner_map_map u v).symm
    change ⟪u, v⟫_ℝ = ⟪v, permIsometry σ (permIsometry σ u)⟫_ℝ at h1
    rw [hodd, inner_neg_right, real_inner_comm] at h1
    rw [real_inner_comm]
    linarith
  have hv_eig : K.toEuclideanLin v = μ • v := by
    rw [show v = permIsometry σ u from rfl, ← permIsometry_commutes_of_apply_perm hKσ u, hKeig,
      map_smul]
  exact ⟨hv_norm, horth, hv_eig, finrank_eigenspace_ge_two_of_pair hu hv_norm horth hKeig hv_eig⟩

/-- If `K` commutes with `σ` and a unit `μ`-eigenvector `u` satisfies
`permIsometry σ u ≠ u` and `permIsometry σ u ≠ -u`, then `K` has an orthogonal unit
`μ`-eigenvector and `2 ≤ finrank ℝ (eigenspace K.toEuclideanLin μ)`. -/
theorem finrank_eigenspace_ge_two_of_perm_ne_pm {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} {σ : I ≃ I} (hKσ : ∀ i j, K (σ i) (σ j) = K i j)
    {u : EuclideanSpace ℝ I} {μ : ℝ} (hu : ‖u‖ = 1) (hKeig : K.toEuclideanLin u = μ • u)
    (hne_pos : permIsometry σ u ≠ u) (hne_neg : permIsometry σ u ≠ -u) :
    (∃ v : EuclideanSpace ℝ I, ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧ K.toEuclideanLin v = μ • v) ∧
      2 ≤ Module.finrank ℝ (Module.End.eigenspace K.toEuclideanLin μ) := by
  let r := permIsometry σ u
  have hr_norm : ‖r‖ = 1 := ((permIsometry σ).norm_map u).trans hu
  have hr_eig : K.toEuclideanLin r = μ • r := by
    rw [show r = permIsometry σ u from rfl, ← permIsometry_commutes_of_apply_perm hKσ u, hKeig,
      map_smul]
  let w := r - ⟪u, r⟫_ℝ • u
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hr_eq : r = ⟪u, r⟫_ℝ • u := sub_eq_zero.mp hw0
    have hsq : |⟪u, r⟫_ℝ| = 1 := by
      have hn := congrArg norm hr_eq
      rw [hr_norm, norm_smul, Real.norm_eq_abs, hu, mul_one] at hn
      exact hn.symm
    rcases abs_eq zero_le_one |>.mp hsq with hc | hc
    · exact hne_pos (by change r = u; rw [hr_eq, hc, one_smul])
    · exact hne_neg (by change r = -u; rw [hr_eq, hc, neg_one_smul])
  let v := ‖w‖⁻¹ • w
  have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm hw_ne
  have hv_orth : ⟪u, v⟫_ℝ = 0 := by
    simp only [v, w, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hu, one_pow,
      mul_one, sub_self, mul_zero]
  have hv_eig : K.toEuclideanLin v = μ • v := by
    simp only [v, w, map_smul, map_sub, hr_eig, hKeig]; module
  exact ⟨⟨v, hv_norm, hv_orth, hv_eig⟩,
    finrank_eigenspace_ge_two_of_pair hu hv_norm hv_orth hKeig hv_eig⟩

/-- **$C_4$-symmetry multiplicity theorem**: any symmetric matrix `K : Matrix I I ℝ` invariant
under an order-4 permutation symmetry `σ` (`σ^4 = 1`, `σ^2 ≠ 1`) possesses an eigenvalue `μ` of
multiplicity at least `2` realized by an orthogonal pair `(u, permIsometry σ u)`. -/
theorem c4_exists_multiplicity_ge_two {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hK : K.IsSymm) {σ : I ≃ I}
    (hKσ : ∀ i j, K (σ i) (σ j) = K i j) (h4 : ∀ i, σ (σ (σ (σ i))) = i)
    (h2 : ∃ i, σ (σ i) ≠ i) :
    ∃ (μ : ℝ) (u : EuclideanSpace ℝ I),
      ‖u‖ = 1 ∧ ⟪u, permIsometry σ u⟫_ℝ = 0 ∧ K.toEuclideanLin u = μ • u ∧
      K.toEuclideanLin (permIsometry σ u) = μ • permIsometry σ u ∧
      2 ≤ Module.finrank ℝ (Module.End.eigenspace K.toEuclideanLin μ) := by
  let R := permIsometry σ
  let W_odd : Submodule ℝ (EuclideanSpace ℝ I) :=
    LinearMap.ker (R.toLinearMap ∘ₗ R.toLinearMap + LinearMap.id)
  have hmem_W : ∀ x, x ∈ W_odd ↔ R (R x) = -x := fun x ↦ by
    simp only [W_odd, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply, add_eq_zero_iff_eq_neg]
    rfl
  obtain ⟨i₀, hi₀⟩ := h2
  let x₀ : EuclideanSpace ℝ I := EuclideanSpace.single i₀ 1 - EuclideanSpace.single (σ (σ i₀)) 1
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ I ↦ v i₀) h0
    simp only [x₀, PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply, PiLp.zero_apply,
      ↓reduceIte, hi₀.symm] at hc
    norm_num at hc
  have hsymm2 : ∀ i, σ.symm (σ.symm i) = σ (σ i) := fun i ↦ by
    simpa only [Equiv.symm_apply_apply] using (congrArg σ.symm (congrArg σ.symm (h4 i))).symm
  have hx₀_mem : x₀ ∈ W_odd := by
    rw [hmem_W]; ext i
    change (EuclideanSpace.single i₀ (1 : ℝ) (σ.symm (σ.symm i)) -
        EuclideanSpace.single (σ (σ i₀)) 1 (σ.symm (σ.symm i))) =
      -(EuclideanSpace.single i₀ (1 : ℝ) i - EuclideanSpace.single (σ (σ i₀)) 1 i)
    rw [hsymm2]
    simp only [EuclideanSpace.single, PiLp.single_apply]
    by_cases hA : i = σ (σ i₀) <;> by_cases hB : i = i₀
    · exact False.elim (hi₀ (hB ▸ hA).symm)
    · have ha1 : σ (σ i) = i₀ := by rw [hA]; exact h4 i₀
      have hL : (if σ (σ i) = i₀ then (1 : ℝ) else 0) -
          (if σ (σ i) = σ (σ i₀) then 1 else 0) = 1 := by simp [ha1, hi₀.symm]
      have hR : -((if i = i₀ then (1 : ℝ) else 0) -
          (if i = σ (σ i₀) then 1 else 0)) = 1 := by simp [hA, hi₀]
      exact hL.trans hR.symm
    · have hb2 : σ (σ i) = σ (σ i₀) := by rw [hB]
      have hL : (if σ (σ i) = i₀ then (1 : ℝ) else 0) -
          (if σ (σ i) = σ (σ i₀) then 1 else 0) = -1 := by simp [hb2, hi₀]
      have hR : -((if i = i₀ then (1 : ℝ) else 0) -
          (if i = σ (σ i₀) then 1 else 0)) = -1 := by simp [hB, hi₀.symm]
      exact hL.trans hR.symm
    · have hc1 : σ (σ i) ≠ i₀ := fun h ↦ hA (by rw [← h]; exact (h4 i).symm)
      have hc2 : σ (σ i) ≠ σ (σ i₀) := fun h ↦ hB (σ.injective (σ.injective h))
      have hL : (if σ (σ i) = i₀ then (1 : ℝ) else 0) -
          (if σ (σ i) = σ (σ i₀) then 1 else 0) = 0 := by simp [hc1, hc2]
      have hR : -((if i = i₀ then (1 : ℝ) else 0) -
          (if i = σ (σ i₀) then 1 else 0)) = 0 := by simp [hA, hB]
      exact hL.trans hR.symm
  have hinv : ∀ v ∈ W_odd, K.toEuclideanLin v ∈ W_odd := fun v hv ↦ by
    rw [hmem_W] at hv ⊢
    change permIsometry σ (permIsometry σ (K.toEuclideanLin v)) = -K.toEuclideanLin v
    rw [permIsometry_commutes_of_apply_perm hKσ v,
      permIsometry_commutes_of_apply_perm hKσ (permIsometry σ v),
      show permIsometry σ (permIsometry σ v) = -v from hv, map_neg]
  let T_odd := K.toEuclideanLin.restrict hinv
  have hT_symm : T_odd.IsSymmetric :=
    (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_iff_isSymm.mpr hK)).restrict_invariant hinv
  have hpos_dim : 0 < Module.finrank ℝ W_odd :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨x₀, hx₀_mem⟩, fun h ↦ hx₀_ne (congrArg Subtype.val h)⟩
  let e_odd := hT_symm.eigenvectorBasis rfl
  let μ := hT_symm.eigenvalues rfl ⟨0, hpos_dim⟩
  let u_sub := e_odd ⟨0, hpos_dim⟩
  let u : EuclideanSpace ℝ I := u_sub
  have hu_norm : ‖u‖ = 1 := by
    change ‖(u_sub : EuclideanSpace ℝ I)‖ = 1
    rw [Submodule.norm_coe]; exact e_odd.orthonormal.1 ⟨0, hpos_dim⟩
  have hu_eig : K.toEuclideanLin u = μ • u :=
    congrArg Subtype.val (hT_symm.apply_eigenvectorBasis rfl ⟨0, hpos_dim⟩)
  obtain ⟨hv_norm, horth, hv_eig, hdim⟩ :=
    c4_odd_eigenvector_orthogonal_pair hKσ hu_norm hu_eig ((hmem_W u).mp u_sub.2)
  exact ⟨μ, u, hu_norm, horth, hu_eig, hv_eig, hdim⟩

private lemma even_finrank_submodule_of_sq_eq_neg_id {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (J : E →ₗᵢ[ℝ] E)
    (hJ : ∀ x, J (J x) = -x) :
    ∀ (n : ℕ) (S : Submodule ℝ E), (∀ x ∈ S, J x ∈ S) → Module.finrank ℝ S = n → 2 ∣ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hS_inv hn
    by_cases h0 : n = 0
    · subst h0; simp
    · have hpos : 0 < Module.finrank ℝ S := by omega
      obtain ⟨v, hv_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
      have hv_coe_ne : (v : E) ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
      let u : E := ‖(v : E)‖⁻¹ • (v : E)
      have hu_S : u ∈ S := S.smul_mem _ v.2
      have hJu_S : J u ∈ S := hS_inv u hu_S
      have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hv_coe_ne
      have hJu_norm : ‖J u‖ = 1 := (J.norm_map u).trans hu_norm
      have hu_orth : ⟪u, J u⟫_ℝ = 0 := by
        have h1 : ⟪u, J u⟫_ℝ = ⟪J u, J (J u)⟫_ℝ := (J.inner_map_map u (J u)).symm
        rw [hJ u, inner_neg_right, real_inner_comm] at h1
        rw [real_inner_comm]; linarith
      let uS : S := ⟨u, hu_S⟩
      let JuS : S := ⟨J u, hJu_S⟩
      let P : Submodule ℝ S := Submodule.span ℝ (Set.range ![uS, JuS])
      have horth_S : Orthonormal ℝ ![uS, JuS] := orthonormal_iff_ite.mpr fun a b ↦ by
        fin_cases a <;> fin_cases b
        · simp only [↓reduceIte]
          change ⟪u, u⟫_ℝ = 1
          rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
        · simpa [uS, JuS] using hu_orth
        · simpa [uS, JuS, real_inner_comm] using hu_orth
        · simp only [↓reduceIte]
          change ⟪J u, J u⟫_ℝ = 1
          rw [real_inner_self_eq_norm_sq, hJu_norm, one_pow]
      have hdim_P : Module.finrank ℝ P = 2 := by
        rw [finrank_span_eq_card horth_S.linearIndependent, Fintype.card_fin]
      have hsum_dim := Submodule.finrank_add_finrank_orthogonal P
      rw [hdim_P, hn] at hsum_dim
      have hge2 : 2 ≤ n := by omega
      let S' : Submodule ℝ E := Pᗮ.map S.subtype
      have hS'_inv : ∀ x ∈ S', J x ∈ S' := by
        rintro _ ⟨y, hy, rfl⟩
        have hy_u : ⟪u, (y : E)⟫_ℝ = 0 := by
          have := (Submodule.mem_orthogonal P y).mp hy uS (Submodule.subset_span ⟨0, rfl⟩)
          simpa [real_inner_comm] using this
        have hy_Ju : ⟪J u, (y : E)⟫_ℝ = 0 := by
          have := (Submodule.mem_orthogonal P y).mp hy JuS (Submodule.subset_span ⟨1, rfl⟩)
          simpa [real_inner_comm] using this
        have hJy_S : J (y : E) ∈ S := hS_inv _ y.2
        refine ⟨⟨J (y : E), hJy_S⟩, ?_, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal]
        intro z hz
        induction hz using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨a, rfl⟩ := hw
          fin_cases a
          · change ⟪u, J (y : E)⟫_ℝ = 0
            have h1 : ⟪u, J (y : E)⟫_ℝ = ⟪J u, J (J (y : E))⟫_ℝ :=
              (J.inner_map_map u (J (y : E))).symm
            rw [hJ (y : E), inner_neg_right] at h1
            linarith [hy_Ju]
          · change ⟪J u, J (y : E)⟫_ℝ = 0
            rw [J.inner_map_map u (y : E), hy_u]
        | zero => simp
        | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
        | smul c _ _ ha => rw [inner_smul_left, ha, mul_zero]
      have hdim_S' : Module.finrank ℝ S' = n - 2 := by
        have hinj : Function.Injective S.subtype := Subtype.val_injective
        rw [Submodule.finrank_map_subtype_eq]
        omega
      have hdvd : 2 ∣ n - 2 := ih (n - 2) (by omega) S' hS'_inv hdim_S'
      obtain ⟨k, hk⟩ := hdvd
      exact ⟨k + 1, by omega⟩

/-- Whenever `σ : I ≃ I` has `σ^4 = id` and fixed-point-free square (`∀ i, σ (σ i) ≠ i`), the
odd-$C_4$ subspace `ker (R² + id)` has dimension at least `Fintype.card I / 2` (in fact
`Fintype.card I ≤ 2 * finrank ℝ W_odd`). -/
theorem c4_odd_subspace_finrank_ge_half {I : Type*} [Fintype I] {σ : I ≃ I}
    (h4 : ∀ i, σ (σ (σ (σ i))) = i) (hfpf : ∀ i, σ (σ i) ≠ i) :
    let R := permIsometry σ
    let W_odd : Submodule ℝ (EuclideanSpace ℝ I) :=
      LinearMap.ker (R.toLinearMap ∘ₗ R.toLinearMap + LinearMap.id)
    Fintype.card I ≤ 2 * Module.finrank ℝ W_odd := by
  classical
  intro R W_odd
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let τ : I → I := fun i ↦ σ (σ i)
  have hτ_inv : ∀ i, τ (τ i) = i := fun i ↦ h4 i
  have hτ_inj : Function.Injective τ := σ.injective.comp σ.injective
  have hτ_ne : ∀ i, τ i ≠ i := hfpf
  let S : Finset I := Finset.univ.filter fun i ↦ (e i).val < (e (τ i)).val
  have hdisj : Disjoint S (S.image τ) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    obtain ⟨y, hy, rfl⟩ := hx2
    have hxy : (e y).val < (e (τ y)).val := (Finset.mem_filter.mp hy).2
    have hyx : (e (τ y)).val < (e (τ (τ y))).val := (Finset.mem_filter.mp hx1).2
    rw [hτ_inv y] at hyx
    omega
  have hunion : S ∪ S.image τ = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
    by_cases hlt : (e i).val < (e (τ i)).val
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
    · right
      have hne : e i ≠ e (τ i) := fun h ↦ hfpf i (e.injective h).symm
      have hgt : (e (τ i)).val < (e i).val := by
        have hne_val : (e i).val ≠ (e (τ i)).val := fun hv ↦ hne (Fin.ext hv)
        omega
      refine ⟨τ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hτ_inv i⟩
      rwa [hτ_inv i]
  have hcard_eq : Fintype.card I = 2 * S.card := by
    calc Fintype.card I = (Finset.univ : Finset I).card := (Finset.card_univ).symm
      _ = (S ∪ S.image τ).card := by rw [hunion]
      _ = S.card + (S.image τ).card := Finset.card_union_of_disjoint hdisj
      _ = S.card + S.card := by rw [Finset.card_image_of_injective S hτ_inj]
      _ = 2 * S.card := by omega
  let v : S → EuclideanSpace ℝ I :=
    fun s ↦ EuclideanSpace.single s.1 1 - EuclideanSpace.single (τ s.1) 1
  have hmem_W : ∀ x, x ∈ W_odd ↔ R (R x) = -x := fun x ↦ by
    simp only [W_odd, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply, add_eq_zero_iff_eq_neg]
    rfl
  have hsymm2 : ∀ i, σ.symm (σ.symm i) = τ i := fun i ↦ by
    simpa only [Equiv.symm_apply_apply] using (congrArg σ.symm (congrArg σ.symm (h4 i))).symm
  have hv_mem : ∀ s : S, v s ∈ W_odd := fun s ↦ by
    rw [hmem_W]; ext i
    change (EuclideanSpace.single s.1 (1 : ℝ) (σ.symm (σ.symm i)) -
        EuclideanSpace.single (τ s.1) 1 (σ.symm (σ.symm i))) =
      -(EuclideanSpace.single s.1 (1 : ℝ) i - EuclideanSpace.single (τ s.1) 1 i)
    rw [hsymm2]
    simp only [EuclideanSpace.single, PiLp.single_apply]
    by_cases hA : i = τ s.1 <;> by_cases hB : i = s.1
    · exact False.elim (hfpf s.1 (hB ▸ hA).symm)
    · have ha1 : τ i = s.1 := by rw [hA]; exact hτ_inv s.1
      have hL : (if τ i = s.1 then (1 : ℝ) else 0) -
          (if τ i = τ s.1 then 1 else 0) = 1 := by simp [ha1, (hτ_ne s.1).symm]
      have hR : -((if i = s.1 then (1 : ℝ) else 0) -
          (if i = τ s.1 then 1 else 0)) = 1 := by simp [hA, hτ_ne s.1]
      exact hL.trans hR.symm
    · have hb2 : τ i = τ s.1 := by rw [hB]
      have hL : (if τ i = s.1 then (1 : ℝ) else 0) -
          (if τ i = τ s.1 then 1 else 0) = -1 := by simp [hb2, hτ_ne s.1]
      have hR : -((if i = s.1 then (1 : ℝ) else 0) -
          (if i = τ s.1 then 1 else 0)) = -1 := by simp [hB, (hτ_ne s.1).symm]
      exact hL.trans hR.symm
    · have hc1 : τ i ≠ s.1 := fun h ↦ hA (by rw [← h]; exact (hτ_inv i).symm)
      have hc2 : τ i ≠ τ s.1 := fun h ↦ hB (hτ_inj h)
      simp [hc1, hc2, hA, hB]
  have hv_ne : ∀ s : S, v s ≠ 0 := fun s h0 ↦ by
    have hc := congrArg (fun x : EuclideanSpace ℝ I ↦ x s.1) h0
    simp only [v, PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply, PiLp.zero_apply,
      ↓reduceIte, (hτ_ne s.1).symm] at hc
    norm_num at hc
  have hv_orth : Pairwise fun a b : S ↦ ⟪v a, v b⟫_ℝ = 0 := by
    intro a b hab
    have hnot_mem : ∀ x ∈ S, τ x ∉ S := fun x hx hτx ↦
      Finset.disjoint_left.mp hdisj hτx (Finset.mem_image_of_mem τ hx)
    have h1 : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    have h2 : a.1 ≠ τ b.1 := fun h ↦ hnot_mem b.1 b.2 (h ▸ a.2)
    have h3 : τ a.1 ≠ b.1 := fun h ↦ hnot_mem a.1 a.2 (h.symm ▸ b.2)
    have h4' : τ a.1 ≠ τ b.1 := fun h ↦ h1 (hτ_inj h)
    simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
      EuclideanSpace.single, PiLp.single_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases ha0 : i = a.1
    · subst ha0; simp [h1, h2]
    · by_cases ha1 : i = τ a.1
      · subst ha1; simp [h3, h4']
      · simp [ha0, ha1]
  let w : S → W_odd := fun s ↦ ⟨v s, hv_mem s⟩
  have hw_ne : ∀ s : S, w s ≠ 0 := fun s h ↦ hv_ne s (congrArg Subtype.val h)
  have hw_orth : Pairwise fun a b : S ↦ ⟪w a, w b⟫_ℝ = 0 := fun a b hab ↦ by
    simpa [w] using hv_orth hab
  have hw_li : LinearIndependent ℝ w := linearIndependent_of_ne_zero_of_inner_eq_zero hw_ne hw_orth
  have hle_dim : S.card ≤ Module.finrank ℝ W_odd := by
    simpa only [Fintype.card_coe] using hw_li.fintype_card_le_finrank
  omega

/-- **Quantitative $C_4$ straddling-rank lower bound**: whenever a symmetric matrix
`K : Matrix I I ℝ` is invariant under an order-4 permutation `σ : I ≃ I` whose square `σ²` is
fixed-point-free (`∀ i, σ (σ i) ≠ i`), every eigenspace of `K|_{W_odd}` has even dimension and `K`
has at least `Fintype.card I / 4` distinct straddling truncation ranks `0 < m < Fintype.card I`
where `λ_m = λ_{m+1}` (`hH.eigenvalues₀ ⟨m - 1, _⟩ = hH.eigenvalues₀ m`). -/
theorem c4_fixedPointFree_straddling_count {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hK : K.IsSymm) (hH : K.IsHermitian := isHermitian_iff_isSymm.mpr hK)
    {σ : I ≃ I} (hKσ : ∀ i j, K (σ i) (σ j) = K i j) (h4 : ∀ i, σ (σ (σ (σ i))) = i)
    (hfpf : ∀ i, σ (σ i) ≠ i) :
    Fintype.card I / 4 ≤
      (Finset.univ.filter fun m : Fin (Fintype.card I) ↦
        if h0 : 0 < m.1 then
          hH.eigenvalues₀ ⟨m.1 - 1, (Nat.sub_lt h0 Nat.zero_lt_one).trans m.isLt⟩ =
            hH.eigenvalues₀ m
        else False).card := by
  classical
  let R := permIsometry σ
  let W_odd : Submodule ℝ (EuclideanSpace ℝ I) :=
    LinearMap.ker (R.toLinearMap ∘ₗ R.toLinearMap + LinearMap.id)
  have hmem_W : ∀ x, x ∈ W_odd ↔ R (R x) = -x := fun x ↦ by
    simp only [W_odd, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply, add_eq_zero_iff_eq_neg]
    rfl
  have hW_dim := c4_odd_subspace_finrank_ge_half h4 hfpf
  change Fintype.card I ≤ 2 * Module.finrank ℝ W_odd at hW_dim
  have hinv_K : ∀ v ∈ W_odd, K.toEuclideanLin v ∈ W_odd := fun v hv ↦ by
    rw [hmem_W] at hv ⊢
    rw [permIsometry_commutes_of_apply_perm hKσ v, permIsometry_commutes_of_apply_perm hKσ (R v),
      hv, map_neg]
  let T_odd := K.toEuclideanLin.restrict hinv_K
  have hT_symm : T_odd.IsSymmetric :=
    (isSymmetric_toEuclideanLin_iff.mpr hH).restrict_invariant hinv_K
  let d := Module.finrank ℝ W_odd
  let e_odd := hT_symm.eigenvectorBasis rfl
  let ν : Fin d → ℝ := hT_symm.eigenvalues rfl
  let Spec_odd : Finset ℝ := Finset.univ.image ν
  let straddleSet : Finset (Fin (Fintype.card I)) :=
    Finset.univ.filter fun m : Fin (Fintype.card I) ↦
      if h0 : 0 < m.1 then
        hH.eigenvalues₀ ⟨m.1 - 1, (Nat.sub_lt h0 Nat.zero_lt_one).trans m.isLt⟩ = hH.eigenvalues₀ m
      else False
  let F : ℝ → Finset (Fin (Fintype.card I)) :=
    fun μ ↦ Finset.univ.filter fun k : Fin (Fintype.card I) ↦ hH.eigenvalues₀ k = μ
  let F_odd : ℝ → Finset (Fin d) := fun μ ↦ Finset.univ.filter fun r : Fin d ↦ ν r = μ
  let e : Fin (Fintype.card I) ≃ I := Fintype.equivOfCardEq (Fintype.card_fin _)
  let b : Fin (Fintype.card I) → EuclideanSpace ℝ I := fun k ↦ hH.eigenvectorBasis (e k)
  have hb_eig : ∀ k, K.toEuclideanLin (b k) = hH.eigenvalues₀ k • b k := fun k ↦
    WithLp.ofLp_injective 2 (by simpa [b, Matrix.IsHermitian.eigenvalues, e] using
      hH.mulVec_eigenvectorBasis (e k))
  have hF_odd_le_Eodd : ∀ μ : ℝ,
      (F_odd μ).card ≤ Module.finrank ℝ (Module.End.eigenspace K.toEuclideanLin μ) := fun μ ↦ by
    have hle : Submodule.span ℝ (Set.range fun r : F_odd μ ↦ (e_odd r.1 : EuclideanSpace ℝ I)) ≤
        Module.End.eigenspace K.toEuclideanLin μ := by
      rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
      have hr : ν r.1 = μ := (Finset.mem_filter.mp r.2).2
      have hval := congrArg Subtype.val (hT_symm.apply_eigenvectorBasis rfl r.1)
      change K.toEuclideanLin (e_odd r.1 : EuclideanSpace ℝ I) =
        ν r.1 • (e_odd r.1 : EuclideanSpace ℝ I) at hval
      rwa [hr] at hval
    have horth_sub : Orthonormal ℝ (fun r : F_odd μ ↦ (e_odd r.1 : EuclideanSpace ℝ I)) :=
      orthonormal_iff_ite.mpr fun a b ↦ by
        change ⟪e_odd a.1, e_odd b.1⟫_ℝ = if a = b then 1 else 0
        by_cases hab : a = b
        · subst hab; simp
        · have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
          simp [hab, orthonormal_iff_ite.mp e_odd.orthonormal a.1 b.1, hne]
    have hsp := finrank_span_eq_card horth_sub.linearIndependent
    rw [Fintype.card_coe] at hsp
    exact le_of_eq_of_le hsp.symm (Submodule.finrank_mono hle)
  have hEodd_eq_Fodd : ∀ μ : ℝ,
      Module.finrank ℝ (Module.End.eigenspace T_odd μ) = (F_odd μ).card := fun μ ↦ by
    have hle1 : Submodule.span ℝ (Set.range fun r : F_odd μ ↦ e_odd r.1) ≤
        Module.End.eigenspace T_odd μ := by
      rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
      have hr : ν r.1 = μ := (Finset.mem_filter.mp r.2).2
      have hval := hT_symm.apply_eigenvectorBasis rfl r.1
      change T_odd (e_odd r.1) = ν r.1 • e_odd r.1 at hval
      rwa [hr] at hval
    have hle2 : Module.End.eigenspace T_odd μ ≤
        Submodule.span ℝ (Set.range fun r : F_odd μ ↦ e_odd r.1) := by
      intro x hx
      have hTx : T_odd x = μ • x := Module.End.mem_eigenspace_iff.mp hx
      have hzero : ∀ r ∉ F_odd μ, ⟪e_odd r, x⟫_ℝ = 0 := fun r hr ↦ by
        have hne : ν r ≠ μ := by
          simpa [F_odd, Finset.mem_filter, Finset.mem_univ, true_and] using hr
        have hsym := hT_symm (e_odd r) x
        rw [hT_symm.apply_eigenvectorBasis rfl r, hTx, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real] at hsym
        have hsym' : ν r * ⟪e_odd r, x⟫_ℝ = μ * ⟪e_odd r, x⟫_ℝ := hsym
        have hmul : (ν r - μ) * ⟪e_odd r, x⟫_ℝ = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
      have hrepr : x = ∑ r : Fin d, ⟪e_odd r, x⟫_ℝ • e_odd r := (e_odd.sum_repr' x).symm
      have hsum_eq : ∑ r : Fin d, ⟪e_odd r, x⟫_ℝ • e_odd r =
          ∑ r ∈ F_odd μ, ⟪e_odd r, x⟫_ℝ • e_odd r := by
        rw [← Finset.sum_add_sum_compl (F_odd μ)]
        have hc : ∑ r ∈ (F_odd μ)ᶜ, ⟪e_odd r, x⟫_ℝ • e_odd r = 0 := Finset.sum_eq_zero fun r hr ↦ by
          rw [hzero r (Finset.mem_compl.mp hr), zero_smul]
        rw [hc, add_zero]
      rw [hrepr, hsum_eq]
      exact Submodule.sum_mem _ fun r hr ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩)
    have heq := le_antisymm hle2 hle1
    have horth_r : Orthonormal ℝ (fun r : F_odd μ ↦ e_odd r.1) :=
      e_odd.orthonormal.comp _ fun a b hab ↦ Subtype.ext hab
    rw [heq, finrank_span_eq_card horth_r.linearIndependent, Fintype.card_coe]
  have hRW_inv : ∀ v ∈ W_odd, R v ∈ W_odd := fun v hv ↦ by
    rw [hmem_W] at hv ⊢
    rw [hv, map_neg]
  let J_W : W_odd →ₗᵢ[ℝ] W_odd :=
    { toLinearMap := R.toLinearMap.restrict hRW_inv
      norm_map' := fun v ↦ R.norm_map (v : EuclideanSpace ℝ I) }
  have hJW_sq : ∀ x : W_odd, J_W (J_W x) = -x := fun x ↦ Subtype.ext ((hmem_W _).mp x.2)
  have hdvd_Fodd : ∀ μ : ℝ, 2 ∣ (F_odd μ).card := fun μ ↦ by
    let Eμ : Submodule ℝ W_odd := Module.End.eigenspace T_odd μ
    have hEμ_inv : ∀ x ∈ Eμ, J_W x ∈ Eμ := fun x hx ↦ by
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      apply Subtype.ext
      change K.toEuclideanLin (R (x : EuclideanSpace ℝ I)) = μ • R (x : EuclideanSpace ℝ I)
      rw [← permIsometry_commutes_of_apply_perm hKσ (x : EuclideanSpace ℝ I)]
      have hKx : K.toEuclideanLin (x : EuclideanSpace ℝ I) = μ • (x : EuclideanSpace ℝ I) :=
        congrArg Subtype.val hx
      rw [hKx, map_smul]
    exact even_finrank_submodule_of_sq_eq_neg_id J_W hJW_sq (F_odd μ).card Eμ hEμ_inv
      (hEodd_eq_Fodd μ)
  have hEK_le_F : ∀ μ : ℝ,
      Module.finrank ℝ (Module.End.eigenspace K.toEuclideanLin μ) ≤ (F μ).card := fun μ ↦ by
    have hle : Module.End.eigenspace K.toEuclideanLin μ ≤
        Submodule.span ℝ (Set.range fun k : F μ ↦ b k.1) := by
      intro x hx
      have hKx : K.toEuclideanLin x = μ • x := Module.End.mem_eigenspace_iff.mp hx
      have hzero : ∀ k ∉ F μ, ⟪b k, x⟫_ℝ = 0 := fun k hk ↦ by
        have hne : hH.eigenvalues₀ k ≠ μ := by
          simpa [F, Finset.mem_filter, Finset.mem_univ, true_and] using hk
        have hsym := (isSymmetric_toEuclideanLin_iff.mpr hH) (b k) x
        rw [hb_eig k, hKx, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hsym
        have hmul : (hH.eigenvalues₀ k - μ) * ⟪b k, x⟫_ℝ = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
      have hrepr : x = ∑ k : Fin (Fintype.card I), ⟪b k, x⟫_ℝ • b k := by
        have hs := (hH.eigenvectorBasis.sum_repr' x).symm
        exact hs.trans (Fintype.sum_equiv e (fun k ↦ ⟪b k, x⟫_ℝ • b k)
          (fun r ↦ ⟪hH.eigenvectorBasis r, x⟫_ℝ • hH.eigenvectorBasis r) fun _ ↦ rfl).symm
      have hsum_eq : ∑ k : Fin (Fintype.card I), ⟪b k, x⟫_ℝ • b k =
          ∑ k ∈ F μ, ⟪b k, x⟫_ℝ • b k := by
        rw [← Finset.sum_add_sum_compl (F μ)]
        have hc : ∑ k ∈ (F μ)ᶜ, ⟪b k, x⟫_ℝ • b k = 0 := Finset.sum_eq_zero fun k hk ↦ by
          rw [hzero k (Finset.mem_compl.mp hk), zero_smul]
        rw [hc, add_zero]
      rw [hrepr, hsum_eq]
      exact Submodule.sum_mem _ fun k hk ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
    have hdim_le : Module.finrank ℝ (Submodule.span ℝ (Set.range fun k : F μ ↦ b k.1)) ≤
        (F μ).card := by
      change Set.finrank ℝ (Set.range fun k : F μ ↦ b k.1) ≤ (F μ).card
      simpa only [Fintype.card_coe] using (finrank_range_le_card (b := fun k : F μ ↦ b k.1))
    exact (Submodule.finrank_mono hle).trans hdim_le
  have hFodd_le_F : ∀ μ : ℝ, (F_odd μ).card ≤ (F μ).card := fun μ ↦
    (hF_odd_le_Eodd μ).trans (hEK_le_F μ)
  let G : ℝ → Finset (Fin (Fintype.card I)) := fun μ ↦
    if hne : (F μ).Nonempty then (F μ).erase ((F μ).min' hne) else ∅
  have hG_sub : ∀ μ ∈ Spec_odd, G μ ⊆ straddleSet := fun μ _ m hm ↦ by
    by_cases hne : (F μ).Nonempty
    · have hGeq : G μ = (F μ).erase ((F μ).min' hne) := by dsimp only [G]; split_ifs; rfl
      rw [hGeq] at hm
      have hm_mem : m ∈ F μ := Finset.mem_of_mem_erase hm
      have hm_ne : m ≠ (F μ).min' hne := Finset.ne_of_mem_erase hm
      have hk0_mem : (F μ).min' hne ∈ F μ := Finset.min'_mem (F μ) hne
      have hk0_le : (F μ).min' hne ≤ m := Finset.min'_le (F μ) m hm_mem
      have hk0_lt : ((F μ).min' hne).1 < m.1 := Fin.lt_def.mp (lt_of_le_of_ne hk0_le hm_ne.symm)
      have hm_pos : 0 < m.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hk0_lt
      have hk0_eq : hH.eigenvalues₀ ((F μ).min' hne) = μ := (Finset.mem_filter.mp hk0_mem).2
      have hm_eq : hH.eigenvalues₀ m = μ := (Finset.mem_filter.mp hm_mem).2
      have hanti1 : hH.eigenvalues₀ m ≤
          hH.eigenvalues₀ ⟨m.1 - 1, (Nat.sub_lt hm_pos Nat.zero_lt_one).trans m.isLt⟩ :=
        hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.sub_le m.1 1))
      have hanti2 :
          hH.eigenvalues₀ ⟨m.1 - 1, (Nat.sub_lt hm_pos Nat.zero_lt_one).trans m.isLt⟩ ≤
            hH.eigenvalues₀ ((F μ).min' hne) :=
        hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hk0_lt))
      have hstr :
          hH.eigenvalues₀ ⟨m.1 - 1, (Nat.sub_lt hm_pos Nat.zero_lt_one).trans m.isLt⟩ =
            hH.eigenvalues₀ m :=
        le_antisymm (hanti2.trans_eq (hk0_eq.trans hm_eq.symm)) hanti1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, by simp only [hm_pos, ↓reduceDIte, hstr]⟩
    · have hGeq : G μ = ∅ := by dsimp only [G]; split_ifs; rfl
      rw [hGeq] at hm
      exact absurd hm (Finset.notMem_empty m)
  have hG_disj : (Spec_odd : Set ℝ).PairwiseDisjoint G := by
    intro μ₁ _ μ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    by_cases h1 : (F μ₁).Nonempty <;> by_cases h2 : (F μ₂).Nonempty
    · have hG1 : G μ₁ = (F μ₁).erase ((F μ₁).min' h1) := by dsimp only [G]; split_ifs; rfl
      have hG2 : G μ₂ = (F μ₂).erase ((F μ₂).min' h2) := by dsimp only [G]; split_ifs; rfl
      rw [hG1] at hm₁; rw [hG2] at hm₂
      have e1 : hH.eigenvalues₀ m = μ₁ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm₁)).2
      have e2 : hH.eigenvalues₀ m = μ₂ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm₂)).2
      exact hne (e1.symm.trans e2)
    · have hG2 : G μ₂ = ∅ := by dsimp only [G]; split_ifs; rfl
      rw [hG2] at hm₂; exact absurd hm₂ (Finset.notMem_empty m)
    · have hG1 : G μ₁ = ∅ := by dsimp only [G]; split_ifs; rfl
      rw [hG1] at hm₁; exact absurd hm₁ (Finset.notMem_empty m)
    · have hG1 : G μ₁ = ∅ := by dsimp only [G]; split_ifs; rfl
      rw [hG1] at hm₁; exact absurd hm₁ (Finset.notMem_empty m)
  have hbi_sub : Spec_odd.biUnion G ⊆ straddleSet := Finset.biUnion_subset.mpr hG_sub
  have hcard_bi : (Spec_odd.biUnion G).card ≤ straddleSet.card := Finset.card_le_card hbi_sub
  rw [Finset.card_biUnion hG_disj] at hcard_bi
  have hG_card : ∀ μ ∈ Spec_odd, (F_odd μ).card / 2 ≤ (G μ).card := fun μ hμ ↦ by
    obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.mp hμ
    have hr₀_mem : r₀ ∈ F_odd μ := Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀⟩
    have hFodd_pos : 0 < (F_odd μ).card := Finset.card_pos.mpr ⟨r₀, hr₀_mem⟩
    have hdvd := hdvd_Fodd μ
    have hFodd_ge2 : 2 ≤ (F_odd μ).card := by omega
    have hF_ge2 : 2 ≤ (F μ).card := hFodd_ge2.trans (hFodd_le_F μ)
    have hne : (F μ).Nonempty := Finset.card_pos.mp (by omega)
    have hGeq : G μ = (F μ).erase ((F μ).min' hne) := by dsimp only [G]; split_ifs; rfl
    rw [hGeq, Finset.card_erase_of_mem (Finset.min'_mem (F μ) hne)]
    have hle_diff : (F_odd μ).card - 1 ≤ (F μ).card - 1 := Nat.sub_le_sub_right (hFodd_le_F μ) 1
    omega
  have hsum_Fodd : ∑ μ ∈ Spec_odd, (F_odd μ).card = d := by
    have hpart : (Finset.univ : Finset (Fin d)) = Spec_odd.biUnion F_odd := by
      ext r; simp [Spec_odd, F_odd]
    have hdisj_odd : (Spec_odd : Set ℝ).PairwiseDisjoint F_odd := by
      intro μ₁ _ μ₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      exact hne ((Finset.mem_filter.mp hr₁).2.symm.trans (Finset.mem_filter.mp hr₂).2)
    calc ∑ μ ∈ Spec_odd, (F_odd μ).card
        = (Spec_odd.biUnion F_odd).card := (Finset.card_biUnion hdisj_odd).symm
      _ = (Finset.univ : Finset (Fin d)).card := by rw [← hpart]
      _ = d := Fintype.card_fin d
  have hsum_half : 2 * (∑ μ ∈ Spec_odd, (F_odd μ).card / 2) = d := by
    rw [Finset.mul_sum]
    have hcongr : ∑ μ ∈ Spec_odd, 2 * ((F_odd μ).card / 2) = ∑ μ ∈ Spec_odd, (F_odd μ).card :=
      Finset.sum_congr rfl fun μ _ ↦ Nat.mul_div_cancel' (hdvd_Fodd μ)
    exact hcongr.trans hsum_Fodd
  have hsum_le : ∑ μ ∈ Spec_odd, (F_odd μ).card / 2 ≤ straddleSet.card :=
    (Finset.sum_le_sum hG_card).trans hcard_bi
  change Fintype.card I / 4 ≤ straddleSet.card
  omega

end C4Symmetry

end Papers.arxiv_2609_26459
